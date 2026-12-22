"""Composites installed as experts, each planned in its own scope (THEORY §28).

``install(store, ref)`` returns the experts a scope sees for an object:

* a primitive is one lazy expert, loaded on first use;
* a constructor is one ``Upcast`` per constructor it refines (§29.3);
* a transparent composite (``exports=None``) is its members' experts in
  member order, each primitive once, at its first occurrence;
* an exporting composite is one ``Export`` per exported contract, and
  nothing else: its members and their types are private to it.

An ``Export`` is an ordinary higher-order expert. Its contract is the
exported contract with the composite's requirements as slots, so the outer
planner fills the requirements exactly as it fills any slot (§20). Inside,
the composite's members and one ``Requirement`` expert per slot form the
inner library; the route for the export is planned there once, by the stable
planner, and requests made inside are resolved by a kernel over that library.
Planning in the outer scope therefore reads only exports, however many
experts the composites hold.

The export declares what its route costs: each internal invocation's
declared cost, map bodies once per element and internal slot fillings by
their declared calls, all at sequence length ``length``; and how often each
requirement is called, as fixed and per-element counts when that count is
affine in the length (no requirement inside nested maps).

``discover(store)`` finds packages contributed by any installed distribution
under the ``nca.packages`` entry-point group, puts them into the store and
binds their names (§28.6). A distribution contributes a package by naming a
callable that takes the store and returns the reference of what it put
there, so domains need no registration in the core and can ship separately.

A package can also be a folder that Elisa and C read without Python
(``native/packages/folders.elisa.inc``); ``nca.agents.write_package_folder``
writes one. A distribution that ships such a folder contributes it with
``contribute = from_folder(Path(__file__).with_name("package"))``, and
``expert_library`` gives the checked native library of one of its experts.
"""

from __future__ import annotations

import os
from collections.abc import Callable, Generator, Sequence
from pathlib import Path
from types import ModuleType
from typing import Any

from nca.abi import (App, Calls, Contract, Manifest, Message, Module, Slot, format_type,
                     parse_type)
from nca.kernel import Kernel
from nca.loader import ExpertStore, LazyExpert
from nca.objects import Composite, Constructor, Names, Primitive, Ref, Store
from nca.objects.store import refused
from nca.native import library_path, load
from nca.optimize import slot_calls
from nca.index import ProducerIndex
from nca.planner import Given, Map, Plan, plan_stable_indexed
from nca.registration import GROUP, contributions
from nca.runtime import execute
from nca.workspace import Workspace


class Requirement:
    """A required slot seen from inside a composite: an expert whose
    implementation is the filling supplied by the current invocation."""

    def __init__(self, name: str, version: str, index: int, slot: Slot) -> None:
        inputs, output = slot
        self.manifest = Manifest(f"{name}/requires/{index}", version, Contract(inputs, output),
                                 cost=0.0)
        self._fillings: list[Callable[..., Any]] = []

    def risk(self, output: Any, *inputs: Any) -> float:
        """Its filling's invocations are charged where they run (§33)."""
        return 0.0

    def invoke(self, *values: Any) -> Any:
        if not self._fillings:
            raise RuntimeError(f"{self.manifest.module_id} invoked outside its composite")
        return self._fillings[-1](*values)


class Upcast:
    """The adapter realizing a refinement: a value of ``S(α…)`` is returned
    unchanged as a value of ``T(α…)`` (§29.3). It has no identity for the
    result cache, since recomputing it is cheaper than looking it up."""

    def __init__(self, constructor: Constructor, index: int) -> None:
        arguments = tuple(f"?a{i}" for i in range(constructor.arity))
        refined = constructor.refines[index]
        self.constructor = constructor
        self.manifest = Manifest(
            f"{constructor.name}/refines/{index}", constructor.version,
            Contract((constructor.type(*arguments),),
                     format_type(App(refined, tuple(parse_type(a) for a in arguments)))),
            cost=0.0, effects=frozenset())

    def risk(self, output: Any, *inputs: Any) -> float:
        return 0.0

    def invoke(self, value: Any) -> Any:
        return value


def charge(node: Plan, length: int, unit: Callable[[Module], float], *,
           strict: bool = False) -> float:
    """Sum of ``unit`` over the invocations of ``node`` at sequence length
    ``length``: map bodies once per element, slot fillings by their declared
    calls (THEORY §28.3, §31.2). A slot of an expert that declares no calls
    is counted once, or, with ``strict``, is an error."""
    if isinstance(node, Given):
        return 0.0
    if isinstance(node, Map):
        return (charge(node.source, length, unit, strict=strict)
                + length * charge(node.body, length, unit, strict=strict))
    calls = slot_calls(node.module.manifest, length)
    if not calls and node.slots:
        if strict:
            raise ValueError(f"{node.module.manifest.module_id} declares no slot calls")
        calls = [1.0] * len(node.slots)
    return (unit(node.module) + sum(charge(arg, length, unit, strict=strict) for arg in node.args)
            + sum(n * charge(sub, length, unit, strict=strict)
                  for n, sub in zip(calls, node.slots)))


def _affine(count: Callable[[int], float]) -> Calls | None:
    fixed, one, two = count(0), count(1), count(2)
    return Calls(fixed, one - fixed) if two - one == one - fixed else None


class Export:
    """One exported contract of a composite, as an expert of the outer scope."""

    accounts_inside = True
    """Its route runs on the caller's risk ledger (§33)."""

    def __init__(self, composite: Composite, index: int, members: Sequence[Module], *,
                 budget: int = 10_000, length: int = 1, fuel: int = 8) -> None:
        assert composite.exports is not None
        exported = composite.exports[index]
        if exported.slots:
            raise ValueError("exported contracts take inputs only; requirements are the slots")
        self.composite = composite
        self.export_index = index
        self.members = tuple(members)
        self.budget = budget
        self.length = length
        self.fuel = fuel
        self.requirements = [Requirement(composite.name, composite.version, i, slot)
                             for i, slot in enumerate(composite.requires)]
        self.library: list[Module] = [*self.members, *self.requirements]
        producer_index = ProducerIndex(self.library)
        route = plan_stable_indexed(producer_index, exported.inputs, exported.output, fuel)
        if route is None:
            raise ValueError(f"{composite.name} cannot implement its export "
                             f"{exported.inputs} ⇒ {exported.output}")
        self.route = route
        self.kernel = Kernel(self.library, index=producer_index, fuel=fuel)
        self.identity = f"{composite.ref}#{index}"
        # Binding identity remains an artifact/export pair. Cache facts must
        # additionally distinguish the planning and execution configuration.
        self.cache_identity = f"{self.identity}/fuel/{fuel}/budget/{budget}/length/{length}"

        def cost(at: int) -> float:
            return charge(route, at, lambda m: m.manifest.cost)

        counts = [_affine(lambda at, r=r: charge(route, at, lambda m: float(m is r)))
                  for r in self.requirements]
        self.manifest = Manifest(
            f"{composite.name}#{index}", composite.version,
            Contract(exported.inputs, exported.output, composite.requires),
            cost=cost(length),
            calls=tuple(c for c in counts if c is not None) if all(counts) else (),
            effects=composite.effects)

    def invoke(self, *values: Any) -> Any:
        count = len(self.requirements)
        fillings, inputs = values[:count], values[count:]
        for requirement, filling in zip(self.requirements, fillings, strict=True):
            requirement._fillings.append(filling)
        try:
            messages = [Message(t, value, "input")
                        for t, value in zip(self.manifest.contract.inputs, inputs, strict=True)]
            return execute(self.route, messages, Workspace(), self.budget, self.kernel).payload
        finally:
            for requirement in self.requirements:
                requirement._fillings.pop()


def _forward(expert: LazyExpert, name: str, default: Any) -> Callable[..., Any]:
    """The implementation's optional rule ``name``, or what its absence means."""
    def rule(*arguments: Any) -> Any:
        own = getattr(expert.store.acquire(expert), name, None)
        return default if own is None else own(*arguments)

    return rule


def install(store: Store, ref: Ref, experts: ExpertStore | None = None, *,
            budget: int = 10_000, length: int = 1, fuel: int = 8) -> list[Module]:
    """Install one object scope; see install_scopes for shared multi-root installation.

    ``fuel`` is the export/nested-kernel planning-depth budget; ``budget``
    separately bounds runtime execution of each exported invocation.
    """
    return install_scopes(store, (ref,), experts, budget=budget, length=length, fuel=fuel)[0]


def install_scopes(store: Store, references: Sequence[Ref], experts: ExpertStore | None = None, *,
                   budget: int = 10_000, length: int = 1, fuel: int = 8) -> tuple[list[Module], ...]:
    """Install ordered roots with shared primitive wrappers across scopes (§36.55).

    Return one scope per input reference, in order. Sharing is scoped to this
    call; independent calls into one residency pool can conflict deliberately.
    Child scopes suspend parent continuations on an explicit stack. Export
    occurrences remain distinct; installation does not load implementations.

    Primitives become lazy experts in ``experts`` (a fresh unbounded store by
    default), each with its reference as identity, so a primitive shared by
    several composites is one expert. Their demand and relevance rules and
    risk reports are the implementation's, read when first asked (loading
    it); without a rule, everything is demanded and relevant, and without a
    report the risk is unreported. ``budget`` bounds the
    invocations of one call of an export, and ``length`` is the sequence
    length at which exports declare their cost.
    """
    experts = experts if experts is not None else ExpertStore()
    made: dict[Ref, Module] = {}
    made_upcasts: dict[Ref, list[Module]] = {}

    def scope(node: Ref) -> Generator[Ref, list[Module], list[Module]]:
        obj = store.get(node)
        if isinstance(obj, Primitive):
            if node in made:
                return [made[node]]
            resolved: dict[Ref, tuple[Module, ...]] = {}
            for dependency in obj.dependencies:
                if dependency not in resolved:
                    resolved[dependency] = tuple((yield dependency))
            prerequisites = dict.fromkeys(
                ref for dependency in obj.dependencies for ref in store.walk(dependency)
                if isinstance(store.get(ref), Primitive))
            for prerequisite in prerequisites:
                if prerequisite not in made:
                    yield prerequisite
            expert = LazyExpert(obj.manifest, lambda: obj.load(resolved.__getitem__),
                                obj.size, experts, identity=node,
                                dependencies=tuple(made[ref] for ref in prerequisites),
                                accounts_inside=obj.accounts_inside)
            expert.demand = _forward(expert, "demand", None)
            expert.relevant = _forward(expert, "relevant", True)
            expert.risk = _forward(expert, "risk", None)
            made[node] = expert
            return [expert]
        if isinstance(obj, Constructor):
            if node not in made_upcasts:
                made_upcasts[node] = [Upcast(obj, i) for i in range(len(obj.refines))]
            return made_upcasts[node]
        if not isinstance(obj, Composite):
            raise ValueError("only experts, composites and constructors can be installed")
        seen: set[int] = set()
        inner = []
        for member in obj.members:
            for expert in (yield member):
                if id(expert) not in seen:
                    seen.add(id(expert))
                    inner.append(expert)
        if obj.exports is None:
            return inner
        return [Export(obj, i, inner, budget=budget, length=length, fuel=fuel)
                for i in range(len(obj.exports))]

    def resolve(root: Ref) -> list[Module]:
        # A child scope suspends its parent instead of using Python recursion.
        pending = [scope(root)]
        result: list[Module] | None = None
        while pending:
            try:
                requested = (next(pending[-1]) if result is None
                             else pending[-1].send(result))
            except StopIteration as completed:
                pending.pop()
                result = completed.value
            else:
                pending.append(scope(requested))
                result = None
        assert result is not None
        return result

    return tuple(resolve(ref) for ref in tuple(references))


def resolve_binding(store: Store, reference: Ref, index: int, expected: Module) -> Module:
    """Resolve an export whose content identity and manifest match the expected module."""
    scope = install(store, reference)
    if type(index) is not int or not 0 <= index < len(scope):
        raise ValueError("invalid feature export position")
    selected = scope[index]
    identity = getattr(expected, "identity", None)
    if (identity is None or identity != getattr(selected, "identity", None)
            or expected.manifest != selected.manifest):
        raise ValueError("binding must match its trained content identity and manifest")
    if isinstance(expected, Export) and expected.cache_identity != selected.cache_identity:
        raise ValueError("binding must preserve export execution configuration")
    return selected


def discover(store: Store, names: Names | None = None, group: str = GROUP) -> Names:
    """Put every package contributed under the entry-point ``group`` into
    ``store``, in name order, and bind each entry point's name to its
    reference in ``names`` (fresh by default).

    A name contributed twice, a name already bound to another reference, a
    contribution that fails and a reference missing from the store are
    errors naming the contribution; nothing is guessed.
    """
    names = names if names is not None else Names()
    for entry in contributions(group):
        try:
            ref = entry.load()(store)
        except Exception as error:
            raise RuntimeError(f"package {entry.name} ({entry.value}) failed") from error
        if ref not in store:
            raise ValueError(f"package {entry.name} returned {ref}, which is not in the store")
        previous = names.bind(entry.name, ref)
        if previous not in (None, ref):
            names.bind(entry.name, previous)
            raise ValueError(f"package {entry.name} is already bound to {previous}")
    return names


def _artifacts() -> ModuleType:
    kernel = load("artifacts")
    if kernel is None:
        raise RuntimeError("reading package folders needs the compiled artifacts kernel")
    return kernel


def listed(*folders: Path) -> dict[str, tuple[Path, Ref]]:
    """The packages that package folders list, by name: the folder of each and its reference.

    Every object in the folders is checked first. A name listed twice is an error.
    """
    kernel = _artifacts()
    try:
        found = kernel.listed_packages(b"".join(library_path(folder) for folder in folders))
    except kernel.PackageError as error:
        raise refused(", ".join(map(str, folders)), error) from error
    texts, ends = found["texts"], [0, *found["ends"]]
    columns = [texts[start:end].decode() for start, end in zip(ends, ends[1:])]
    return {name: (folders[owner], reference) for name, reference, owner
            in zip(columns[::4], columns[3::4], found["folders"], strict=True)}


def from_folder(folder: Path, name: str | None = None) -> Callable[[Store], Ref]:
    """A contribution for ``discover``: package ``name`` of the package folder ``folder``, or the
    only one it lists. The folder is read, and all its objects put into the store, when called."""
    def contribute(store: Store) -> Ref:
        packages = listed(folder)
        if name is None and len(packages) != 1:
            raise ValueError(f"{folder} lists {len(packages)} packages; name one")
        if name is not None and name not in packages:
            raise LookupError(f"{folder} lists no package {name}")
        _, reference = packages[name if name is not None else next(iter(packages))]
        store.update(Store.open(folder / "store"))
        return reference

    return contribute


def expert_library(folder: Path, reference: Ref) -> Path:
    """The library in ``folder`` that implements the expert ``reference`` names, once its bytes
    match the digest the expert's object gives as weights and its manifest matches the object's.
    Opening it to compare runs its initialisers."""
    kernel = _artifacts()
    try:
        path = kernel.expert_library(library_path(folder)[:-1], reference.encode())
    except kernel.PackageError as error:
        raise refused(f"{folder}: {reference}", error) from error
    return Path(os.fsdecode(path[:-1]))
