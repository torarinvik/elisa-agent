"""Stores of package objects, which Elisa keeps, and mutable names for references."""
from __future__ import annotations

import json
from array import array
from collections.abc import Iterator, Mapping, Sequence
from pathlib import Path
from types import ModuleType
from typing import Any

from nca import objects as _api
from nca.held import Held
from nca.native import library_path, required

_REFUSALS = {
    "Folder": "the folder cannot be read",
    "File": "a file cannot be read",
    "Digest": "a file does not match its digest",
    "NotCanonical": "an object is not in its canonical encoding",
    "Fields": "an object lacks a field, or has one too many or of the wrong kind",
    "Missing": "objects refer to references missing from the store",
    "Refused": "an attestation is no part of an object, and only a constructor builds types",
    "Arity": "a constructor is applied to more or fewer arguments than its arity, or refines one of another arity",
    "Effects": "an object does not declare the effects of one that it is made of",
    "Conflict": "another content stands under an object's name",
    "Listing": "the list of packages is damaged or names a package twice",
    "Kind": "the object is of another kind",
    "Text": "a name, a distribution or a version is not text",
    "Changed": "a file changed while it was copied",
    "Library": "the expert library cannot be opened, or its manifest is not well formed",
    "Manifest": "the expert library describes another expert than the object does",
}


def refused(place: Path | str, error: RuntimeError) -> Exception:
    """The error to raise where the native reader of package folders refuses ``place``."""
    variant = getattr(error, "variant", None) or ""
    kind = OSError if variant in ("Folder", "File", "Changed") else ValueError
    return kind(f"{place}: {_REFUSALS.get(variant, 'refused')}")


class Store(Held, decided=("effects",)):
    """Objects by reference, and attestations by subject.

    ``put`` admits an object only once every reference it depends on is
    present: a primitive's dependencies or a composite's members (whose effects
    its declaration must cover), an attestation's subject, a constructor's refined constructors
    (of equal arity), and every constructor its contracts mention (applied
    to as many arguments as its arity), so every stored object is a
    well-formed DAG node. ``save`` and ``open`` keep one canonical JSON file per object,
    named by its digest. Elisa holds the canonical encodings and does all this; decoded
    objects are independent views.
    """

    def __init__(self) -> None:
        self._kernel: ModuleType = required("artifacts")
        self._held: Any = self._kernel.new_store()

    def __contains__(self, ref: object) -> bool:
        return isinstance(ref, str) and self._kernel.has(self._held, ref.encode("utf-8", "replace"))

    def __len__(self) -> int:
        return self._kernel.count(self._held)

    def _asked(self, ask: Any, ref: _api.Ref) -> bytes:
        """What the kernel says about an object that is here."""
        try:
            return ask(self._held, ref.encode("utf-8", "replace"))
        except self._kernel.PackageError as error:
            raise KeyError(ref) from error

    def references(self) -> list[_api.Ref]:
        """The reference of every object, in the order they joined."""
        return _api.references(self._kernel.references(self._held))

    def encoding(self, ref: _api.Ref) -> bytes:
        """The canonical encoding of an object."""
        return self._asked(self._kernel.encoding, ref)

    def put(self, obj: _api.Object) -> _api.Ref:
        return self._put(_api.canonical(obj.data()))

    def _put(self, encoded: bytes) -> _api.Ref:
        try:
            return self._kernel.put(self._held, encoded).decode("ascii")
        except self._kernel.PackageError as error:
            if error.variant == "Missing":
                missing = self._kernel.missing(self._held, encoded).decode("ascii")
                raise KeyError(f"{missing}, needed by {self._kernel.reference_of(encoded).decode()}, is not in the store") from error
            raise refused(self._kernel.reference_of(encoded).decode(), error) from error

    def __getstate__(self) -> dict[str, object]:
        return {"_objects": {ref: self.encoding(ref) for ref in self.references()}}

    def __setstate__(self, state: Mapping[str, Any]) -> None:
        if hasattr(self, "_held"):
            raise ValueError("artifact restore requires a fresh instance")
        records = state["_objects"]
        if not isinstance(records, dict):
            raise ValueError("invalid artifact store state")
        restored = Store()
        for ref, value in records.items():
            # Earlier states held the objects themselves.
            encoded = value if isinstance(value, bytes) else _api.canonical(value.data())
            if _api.reference_of(encoded) != ref:
                raise ValueError("artifact digest mismatch")
            restored._put(encoded)
        self._kernel, self._held = restored._kernel, restored._held

    def update(self, other: Store) -> None:
        """Put every object of ``other``, in the order they joined it."""
        for ref in other.references():
            self._put(other.encoding(ref))

    def get(self, ref: _api.Ref) -> _api.Object:
        """Return a freshly decoded view; its mutations cannot change the store."""
        return _api.object_from(json.loads(self.encoding(ref)))

    def effects(self, ref: _api.Ref) -> frozenset[str] | None:
        obj = self.get(ref)
        if isinstance(obj, _api.Primitive):
            return obj.manifest.effects
        if isinstance(obj, _api.Composite):
            return obj.effects
        if isinstance(obj, _api.Constructor):
            return frozenset()  # Its upcasts return their input.
        raise ValueError("attestations have no effects")

    def attestations(self, subject: _api.Ref, kind: str | None = None) -> list[_api.Attestation]:
        """The attestations about ``subject``, in the order they were stored."""
        if subject not in self:
            return []
        found = map(self.get, _api.references(self._asked(self._kernel.claims, subject)))
        return [claim for claim in found if isinstance(claim, _api.Attestation) and kind in (None, claim.kind)]

    def flatten(self, ref: _api.Ref) -> list[_api.Ref]:
        """Primitives in first member occurrence order (§28.2).

        Expand exported and transparent composites, but never a primitive's
        executable dependencies. Shared composites are visited only once.
        """
        return _api.references(self._asked(self._kernel.experts, ref))

    def walk(self, ref: _api.Ref) -> Iterator[_api.Ref]:
        """Every reachable object once, dependencies first, without recursion."""
        return iter(_api.references(self._asked(self._kernel.needed, ref)))

    def scopes(self, references: Sequence[_api.Ref]) -> dict[str, Any]:
        """What installing objects takes, as Elisa finds it (``StoredScopes`` in ``python_objects.elisa.inc``)."""
        try:
            return self._kernel.scopes(self._held, "".join(references).encode("utf-8", "replace"))
        except self._kernel.PackageError as error:
            if error.variant == "Missing":
                list(map(self.encoding, references))  # names the one that is missing
            raise ValueError("only experts, composites and constructors can be installed") from error

    def save(self, directory: Path) -> None:
        """Publish complete files without overwriting existing artifact names.

        An interrupted save can leave a dependency-first completed prefix;
        it is not a transaction over the whole directory. A file under preparation has
        another name, which ``open`` ignores, and is removed when its writing fails.
        """
        try:
            self._kernel.save_store(self._held, library_path(directory)[:-1])
        except self._kernel.PackageError as error:
            raise refused(directory, error) from error

    def write_folder(self, directory: Path, texts: bytes, ends: array[int], files: Sequence[Path]) -> None:
        """Write a folder of packages for ``nca.agents.write_package_folder``, which packs what it lists."""
        try:
            self._kernel.write_folder(self._held, library_path(directory)[:-1], texts, ends, b"".join(map(library_path, files)))
        except self._kernel.PackageError as error:
            raise refused(directory, error) from error

    @classmethod
    def open(cls, directory: Path) -> Store:
        """Read every object in ``directory``, checking that each file is the canonical
        encoding its name is the digest of. Names, versions and other texts that are not
        strings are refused. A folder that is not there holds nothing."""
        store = cls()
        if directory.is_dir():
            try:
                store._kernel.add_folder(store._held, library_path(directory)[:-1])
            except store._kernel.PackageError as error:
                raise refused(directory, error) from error
        return store


class Names:
    """Mutable names for immutable references (§28.6)."""

    def __init__(self) -> None:
        self._names: dict[str, _api.Ref] = {}

    def bind(self, name: str, ref: _api.Ref) -> _api.Ref | None:
        """Point ``name`` at ``ref`` and return what it pointed at before."""
        previous = self._names.get(name)
        self._names[name] = ref
        return previous

    def resolve(self, name: str) -> _api.Ref:
        return self._names[name]

    def items(self) -> list[tuple[str, _api.Ref]]:
        return sorted(self._names.items())
