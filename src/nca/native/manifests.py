"""The manifests native expert libraries export (THEORY §93), read as the core checked them.

A library describes itself through its entry ``nca_manifest_v1``. The core reads that
manifest, checks that it is well formed and that the library exports every entry it names,
and hands Python the checked bytes, which this module turns into an
:class:`nca.abi.Manifest`. The core also finds the libraries in a folder (§93.4), as the
standalone runner does. Python registration takes manifests from here rather than writing
its own, so the library is the one source of truth.
"""

from __future__ import annotations

import os
import struct
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from types import ModuleType
from typing import TypeVar

from nca import native
from nca.abi import Calls, Contract, Manifest, Slot

MAGIC = b"NCAM"
FORMAT_VERSION = 1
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
    reader = _Reader(data)
    if reader.raw(len(MAGIC)) != MAGIC or reader.count() != FORMAT_VERSION:
        raise ValueError("not a version 1 manifest")
    identity, version = reader.text(), reader.text()
    inputs, output = reader.texts(), reader.text()
    slots: tuple[Slot, ...] = tuple((reader.texts(), reader.text()) for _ in range(reader.count()))
    cost, calls = reader.number(), reader.calls()
    expected = reader.calls() if reader.flag() else None
    effects = frozenset(reader.texts()) if reader.flag() else None
    entries = reader.texts()
    reader.finish()
    manifest = Manifest(module_id=identity, version=version, contract=Contract(inputs, output, slots),
                        cost=cost, calls=calls, expected_calls=expected, effects=effects)
    return manifest, entries


_Item = TypeVar("_Item")


class _Reader:
    """Reads the fields of an encoding in order: little-endian counts and doubles, texts and flags."""

    def __init__(self, data: bytes) -> None:
        self._data = data
        self._at = 0

    def raw(self, length: int) -> bytes:
        if length > len(self._data) - self._at:
            raise ValueError("the manifest ends inside a field")
        start, self._at = self._at, self._at + length
        return self._data[start:self._at]

    def count(self) -> int:
        return int(struct.unpack("<I", self.raw(4))[0])

    def number(self) -> float:
        return float(struct.unpack("<d", self.raw(8))[0])

    def flag(self) -> bool:
        value = self.raw(1)[0]
        if value > 1:
            raise ValueError("an optional part's flag is neither nought nor one")
        return value == 1

    def text(self) -> str:
        return self.raw(self.count()).decode("utf-8")

    def texts(self) -> tuple[str, ...]:
        return tuple(self._repeated(self.text))

    def calls(self) -> tuple[Calls, ...]:
        return tuple(Calls(fixed, per_element) for fixed, per_element in
                     self._repeated(lambda: (self.number(), self.number())))

    def finish(self) -> None:
        if self._at != len(self._data):
            raise ValueError("bytes follow the manifest")

    def _repeated(self, item: Callable[[], _Item]) -> list[_Item]:
        return [item() for _ in range(self.count())]

