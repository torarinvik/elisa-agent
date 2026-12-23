"""Content-addressed objects: experts, composites, attestations and type
constructors (THEORY §28, §29).

Every object is immutable data identified by the SHA-256 digest of its
canonical encoding, its *reference*. There are four kinds:

* ``Primitive``: one expert, its manifest and how to load its implementation
  (an entry point, JSON arguments, and the digest of its weights);
* ``Composite``: an ordered list of member references, each a primitive or a
  composite, with the slots it requires from its surroundings and the
  contracts it exports (``None`` exports every member: a transparent
  composite);
* ``Attestation``: a claim about another object, such as calibration
  temperatures, an audit or a signature, kept beside its subject rather than
  inside it;
* ``Constructor``: a type constructor, its arity, meaning and the
  constructors it refines. Its reference is its name in type terms, so a
  contract that mentions it names exactly this constructor.

A composite names its members by reference, so composites form a DAG with
shared members, and since a reference is computed from contents that
include the references of the members, no object can contain itself.
Human-readable names are a separate, mutable layer (``Names``) pointing at
references, as branch names point at commits.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Union

from nca.abi import App, Calls, Contract, Manifest, Module, Slot, format_type, parse_type
from nca.native import library_path, required
from nca.objects import loaders

Ref = str
"""``"sha256:"`` followed by 64 hexadecimal digits."""

Json = Union[None, bool, int, float, str, list["Json"], dict[str, "Json"]]

_KINDS = str, int, float, bool, type(None), tuple, dict, list
"""The types that a canonical value is made of, in the order in which the kernel knows them."""
_REFUSED: Mapping[str, tuple[type[Exception], str]] = {
    "Unsupported": (TypeError, "canonical encoding needs JSON values"),
    "Infinite": (ValueError, "canonical encoding needs finite numbers"),
    "Name": (ValueError, "canonical encoding needs string keys")}


def canonical(value: Any) -> bytes:
    """The canonical encoding: JSON with sorted keys and no insignificant
    whitespace. Tuples encode as lists; non-finite floats are rejected."""
    kernel = required("artifacts")
    try:
        return kernel.canonical(value, _KINDS)
    except kernel.CanonicalObjectError as error:
        kind, reason = _REFUSED[error.variant]
        raise kind(reason) from None


def references(joined: bytes) -> list[Ref]:
    """References of 71 characters each, one after another."""
    text = joined.decode("ascii")
    return [text[start:start + 71] for start in range(0, len(text), 71)]


def reference_of(encoded: bytes) -> Ref:
    """The reference of an object by its canonical encoding."""
    return required("artifacts").reference_of(encoded).decode("ascii")


def digest(value: Any) -> Ref:
    """The reference of ``value``'s canonical encoding."""
    return reference_of(canonical(value))


def file_digest(path: Path) -> Ref:
    """The reference of a file's bytes, for weights."""
    kernel = required("artifacts")
    try:
        return "sha256:" + kernel.file_digest(library_path(path)).decode("ascii")
    except kernel.PackageError as error:
        raise (OSError if path.exists() else FileNotFoundError)(f"{path}: cannot be read") from error


def _slots_data(slots: Sequence[Slot]) -> list[Json]:
    return [[list(inputs), output] for inputs, output in slots]


def _slots_from(data: Sequence[Any]) -> tuple[Slot, ...]:
    return tuple((tuple(inputs), output) for inputs, output in data)


def contract_data(contract: Contract) -> dict[str, Json]:
    return {"inputs": list(contract.inputs), "output": contract.output,
            "slots": _slots_data(contract.slots),
            "relevant": [list(r) for r in contract.relevant]}


def contract_from(data: Mapping[str, Any]) -> Contract:
    return Contract(tuple(data["inputs"]), data["output"], _slots_from(data["slots"]),
                    tuple(tuple(r) for r in data["relevant"]))


def _calls_data(calls: Sequence[Calls] | None) -> list[Json] | None:
    return None if calls is None else [[c.fixed, c.per_element] for c in calls]


def _calls_from(data: Sequence[Any] | None) -> tuple[Calls, ...] | None:
    return None if data is None else tuple(Calls(fixed, per) for fixed, per in data)


def manifest_data(manifest: Manifest) -> dict[str, Json]:
    data: dict[str, Json] = {"module_id": manifest.module_id, "version": manifest.version,
                            "contract": contract_data(manifest.contract), "cost": manifest.cost,
                            "calls": _calls_data(manifest.calls),
                            "expected_calls": _calls_data(manifest.expected_calls),
                            "effects": None if manifest.effects is None else sorted(manifest.effects)}
    if manifest.witness is not None:
        data["witness"] = manifest.witness
    if manifest.witness_queries:
        data["witness_queries"] = True
    return data


def manifest_from(data: Mapping[str, Any]) -> Manifest:
    effects = data["effects"]
    return Manifest(data["module_id"], data["version"], contract_from(data["contract"]),
                    data["cost"], _calls_from(data["calls"]) or (),
                    _calls_from(data["expected_calls"]),
                    None if effects is None else frozenset(effects), data.get("witness"),
                    data.get("witness_queries", False))


@dataclass(frozen=True)
class Primitive:
    """One expert: its manifest and how to load its implementation.

    ``entry`` names a callable: a loader identifier registered under
    ``nca.loaders`` (``loaders``), which survives code moves, or else a
    ``"package.module:attribute"`` import path. Loading calls it with
    ``arguments`` and expects a module whose manifest equals this one.
    ``weights`` is the digest of the bytes the implementation loads, so
    implementations that differ only in their weights differ in reference.
    Nonempty ``dependencies`` resolve to ordered executable scopes passed as
    the factory's reserved ``dependencies`` keyword. Factories retain these
    lazy modules; they must not invoke them during loading.
    """

    manifest: Manifest
    entry: str
    arguments: Mapping[str, Json] = field(default_factory=dict)
    weights: Ref | None = None
    size: int = 0
    """Resident bytes once loaded, for the expert store's budget."""
    dependencies: tuple[Ref, ...] = ()
    """Executable scopes passed lazily to the factory, in order (§28.7)."""
    accounts_inside: bool = False
    """Runs its own risk-ledger accounting; known before lazy loading."""

    def __post_init__(self) -> None:
        if type(self.accounts_inside) is not bool:
            raise ValueError("internal accounting declaration must be Boolean")

    def data(self) -> dict[str, Json]:
        data: dict[str, Json] = {"kind": "primitive", "manifest": manifest_data(self.manifest),
                                "entry": self.entry, "arguments": dict(self.arguments),
                                "weights": self.weights, "size": self.size}
        if self.dependencies:
            data["dependencies"] = list(self.dependencies)
        if self.accounts_inside:
            data["accounts_inside"] = True
        return data

    @property
    def ref(self) -> Ref:
        return digest(self.data())

    def load(self, resolve: Callable[[Ref], Sequence[Module]] | None = None) -> Any:
        target = loaders.resolve(self.entry)
        arguments: dict[str, Any] = dict(self.arguments)
        if self.dependencies:
            if resolve is None:
                raise ValueError("loading dependencies needs a scope resolver")
            if "dependencies" in arguments:
                raise ValueError("dependencies is reserved for resolved expert scopes")
            arguments["dependencies"] = tuple(tuple(resolve(ref)) for ref in self.dependencies)
        implementation = target(**arguments)
        if implementation.manifest != self.manifest:
            raise ValueError(f"{self.entry} produced {implementation.manifest.ref}, "
                             f"not the declared {self.manifest.ref}")
        accounting = getattr(implementation, "accounts_inside", False)
        if type(accounting) is not bool or accounting != self.accounts_inside:
            raise ValueError(f"{self.entry} changed its declared internal accounting")
        return implementation


@dataclass(frozen=True)
class Composite:
    """An ordered list of experts, primitive or composite, used as one expert.

    ``requires`` are slots its surroundings must fill, as for any
    higher-order expert (§20); ``exports`` are the contracts it offers, each
    implemented by planning over the members and the required slots.
    ``exports=None`` makes it transparent: installing it installs its members
    in order.
    """

    name: str
    version: str
    members: tuple[Ref, ...]
    requires: tuple[Slot, ...] = ()
    exports: tuple[Contract, ...] | None = None
    effects: frozenset[str] | None = None
    """Effects it may have; must include every member's declared effects."""

    def data(self) -> dict[str, Json]:
        return {"kind": "composite", "name": self.name, "version": self.version,
                "members": list(self.members), "requires": _slots_data(self.requires),
                "exports": (None if self.exports is None
                            else [contract_data(c) for c in self.exports]),
                "effects": None if self.effects is None else sorted(self.effects)}

    @property
    def ref(self) -> Ref:
        return digest(self.data())


@dataclass(frozen=True)
class Attestation:
    """A claim of ``kind`` about the object ``subject`` (§28.4), made by
    ``issuer``. A signed attestation's issuer is a public key, written
    ``scheme:key``, and ``signature`` signs its unsigned data (§32)."""

    subject: Ref
    kind: str
    claim: Mapping[str, Json]
    issuer: str = ""
    signature: str | None = None

    def unsigned(self) -> dict[str, Json]:
        """What a signature signs."""
        return {"kind": "attestation", "subject": self.subject, "claim_kind": self.kind,
                "claim": dict(self.claim), "issuer": self.issuer}

    def data(self) -> dict[str, Json]:
        data = self.unsigned()
        if self.signature is not None:
            data["signature"] = self.signature
        return data

    @property
    def ref(self) -> Ref:
        return digest(self.data())


@dataclass(frozen=True)
class Constructor:
    """A type constructor (§29.1). ``meaning`` states what its values are and
    how they are represented; ``refines`` lists constructors of the same
    arity whose values include its own, with the same representation
    (§29.2)."""

    name: str
    version: str
    arity: int
    meaning: str
    refines: tuple[Ref, ...] = ()

    def data(self) -> dict[str, Json]:
        return {"kind": "constructor", "name": self.name, "version": self.version,
                "arity": self.arity, "meaning": self.meaning, "refines": list(self.refines)}

    @property
    def ref(self) -> Ref:
        return digest(self.data())

    def type(self, *arguments: str) -> str:
        """The type this constructor builds from ``arguments``."""
        if len(arguments) != self.arity:
            raise ValueError(f"{self.name} takes {self.arity} arguments, not {len(arguments)}")
        return format_type(App(self.ref, tuple(parse_type(a) for a in arguments)))


Object = Union[Primitive, Composite, Attestation, Constructor]


def object_from(data: Mapping[str, Any]) -> Object:
    kind = data["kind"]
    if kind == "primitive":
        return Primitive(manifest_from(data["manifest"]), data["entry"], data["arguments"],
                         data["weights"], data["size"], tuple(data.get("dependencies", ())),
                         data.get("accounts_inside", False))
    if kind == "composite":
        exports = data["exports"]
        effects = data["effects"]
        return Composite(data["name"], data["version"], tuple(data["members"]),
                         _slots_from(data["requires"]),
                         None if exports is None else tuple(contract_from(c) for c in exports),
                         None if effects is None else frozenset(effects))
    if kind == "attestation":
        return Attestation(data["subject"], data["claim_kind"], data["claim"], data["issuer"],
                           data.get("signature"))
    if kind == "constructor":
        return Constructor(data["name"], data["version"], data["arity"], data["meaning"],
                           tuple(data["refines"]))
    raise ValueError(f"unknown object kind {kind!r}")


def constructors(contracts: Sequence[Contract]) -> dict[Ref, int]:
    """The constructor references ``contracts`` mention, with the number of
    arguments each is applied to."""
    types = [type_id for contract in contracts for type_id in (
        *contract.inputs, contract.output, *(t for inputs, output in contract.slots for t in (*inputs, output)))]
    kernel = required("artifacts")
    try:
        found = kernel.constructors(",".join(types).encode())
    except kernel.PackageError as error:
        raise ValueError("a constructor is applied to different numbers of arguments") from error
    return dict(zip(references(found["references"]), found["arguments"], strict=True))


def primitive(module: Any, entry: str, arguments: Mapping[str, Json] | None = None,
              weights: Ref | None = None, size: int = 0,
              dependencies: tuple[Ref, ...] = ()) -> Primitive:
    """Describe a module and its internal-accounting declaration for a loader."""
    return Primitive(module.manifest, entry, dict(arguments or {}), weights, size, dependencies,
                     getattr(module, "accounts_inside", False))

from nca.objects.store import Names as Names, Store as Store
