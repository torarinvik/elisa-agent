"""The manifests native expert libraries export (THEORY §93), read as the core checked them.

A library describes itself through its entry ``nca_manifest_v1``. The core reads that
manifest, checks that it is well formed and that the library exports every entry it names,
and tells Python what it says, which this module turns into an
:class:`nca.abi.Manifest`. The core also finds the libraries in a folder (§93.4), as the
standalone runner does. Python registration takes manifests from here rather than writing
its own, so the library is the one source of truth.
"""

from __future__ import annotations

import os
from dataclasses import dataclass
from pathlib import Path
from types import ModuleType

from nca import native
from nca.abi import Calls, Contract, Manifest, Slot

STEPS = {"nca_step_v1": 1, "nca_step_v2": 2, "nca_step_v3": 3}
"""The step entries by the expert ABI version they implement."""

_ROOM = 4096
"""Bytes offered for a manifest first; a longer one is read again with the room it asks for."""


class RefusedLibrary(ValueError):
    """The core refused a library's manifest.

    ``reason`` names why, as the core's ``ManifestError`` variant: ``Unopened``,
    ``Undescribed``, ``UnknownVersion``, ``MissingEntry`` and the other conditions of §93.3.
    """

    def __init__(self, library: Path, reason: str) -> None:
        super().__init__(f"{library}: refused ({reason})")
        self.library = library
        self.reason = reason


@dataclass(frozen=True, slots=True)
class Described:
    """A native expert library with the manifest it exports and the entries it names."""

    library: Path
    manifest: Manifest
    entries: tuple[str, ...]

    @property
    def abi(self) -> int | None:
        """The expert ABI version of its step, or ``None`` for a learner that fits its step."""
        return next((version for entry, version in STEPS.items() if entry in self.entries), None)


@dataclass(frozen=True, slots=True)
class Discovered:
    """The expert libraries in a folder as the core found them (§93.4): those it accepted, by the reference of
    their manifests, and those it refused, with the reason, as in :class:`RefusedLibrary`."""

    found: dict[str, Described]
    refused: dict[Path, str]


def read(library: Path) -> Described:
    """The manifest of the expert library at ``library``, once the core has checked it."""
    kernel = _kernel()
    path = native.library_path(library)
    output = bytearray(_ROOM)
    try:
        length = kernel.describe_library(path, output)
        if length > len(output):
            output = bytearray(length)
            length = kernel.describe_library(path, output)
    except kernel.ManifestError as error:
        raise RefusedLibrary(Path(library), error.variant or f"code {error.code}") from error
    manifest, entries = decoded(bytes(output[:length]))
    return Described(Path(library), manifest, entries)


def discovered(folder: Path) -> Discovered:
    """Every expert library directly in ``folder``, whose name ends in ``.so`` or ``.dylib``, as the core
    finds them: in name order, a library it refuses recorded with the reason rather than stopping the search,
    and of two that export one reference the later refused as a ``Duplicate``."""
    kernel = _kernel()
    try:
        found = kernel.discover_libraries(native.library_path(folder))
    except kernel.ManifestError as error:
        raise RefusedLibrary(Path(folder), error.variant or f"code {error.code}") from error
    accepted: dict[str, Described] = {}
    refused: dict[Path, str] = {}
    path_start = manifest_start = 0
    for path_end, manifest_end, refusal in zip(found["path_ends"], found["manifest_ends"], found["refusals"],
                                               strict=True):
        library = Path(os.fsdecode(found["paths"][path_start:path_end - 1]))
        if refusal:
            refused[library] = kernel.ManifestError.variants[refusal - 1]
        else:
            manifest, entries = decoded(bytes(found["manifests"][manifest_start:manifest_end]))
            accepted[manifest.ref] = Described(library, manifest, entries)
        path_start, manifest_start = path_end, manifest_end
    return Discovered(accepted, refused)


def _kernel() -> ModuleType:
    kernel = native.load("episodes")
    if kernel is None:
        raise RuntimeError("reading manifests needs the compiled episodes kernel")
    return kernel


def decoded(data: bytes) -> tuple[Manifest, tuple[str, ...]]:
    """The manifest and the entries in ``data``, a version 1 encoding (§93.2)."""
    kernel = _kernel()
    try:
        told = kernel.read_manifest(data)
    except kernel.ManifestError as error:
        raise ValueError(f"these bytes are no manifest ({error.variant})") from error
    contract = told["contract"]
    slots: tuple[Slot, ...] = tuple((tuple(slot["inputs"]), slot["output"]) for slot in contract["slots"])
    calls, expected = (tuple(Calls(**call) for call in told[name]) for name in ("calls", "expected"))
    manifest = Manifest(module_id=told["identity"], version=told["version"], cost=told["cost"], calls=calls,
                        contract=Contract(tuple(contract["inputs"]), contract["output"], slots),
                        expected_calls=expected if told["expects"] else None,
                        effects=frozenset(told["effects"]) if told["limits"] else None)
    return manifest, tuple(told["entries"])
