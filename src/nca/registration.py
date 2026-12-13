"""Entry points shared by native discovery and composite installation."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from importlib import metadata
from typing import TYPE_CHECKING, TypeVar

if TYPE_CHECKING:
    from nca.episodes import PortExpert

GROUP = "nca.packages"

_Provider = TypeVar("_Provider", bound=Callable[..., object])


def contributions(group: str = GROUP) -> list[metadata.EntryPoint]:
    """Enumerate package providers deterministically before importing any of them."""
    found = sorted(metadata.entry_points(group=group), key=lambda entry: entry.name)
    for previous, entry in zip(found, found[1:]):
        if previous.name == entry.name:
            raise ValueError(f"package {entry.name} is contributed twice: "
                             f"{previous.value} and {entry.value}")
    return found


def implements(ports: Mapping[str, PortExpert]) -> Callable[[_Provider], _Provider]:
    """Attach native implementations of a package's modules, keyed by module identity, to its installer.

    A module keeps its manifest, contract and effects; the port only says which native library runs it
    in a graph session. Nothing is opened or checked for existence here.
    """
    from nca.episodes import PortExpert

    if not all(isinstance(name, str) and name and isinstance(port, PortExpert) for name, port in ports.items()):
        raise TypeError("native ports map nonempty module identities to port experts")
    frozen = dict(ports)

    def register(provider: _Provider) -> _Provider:
        if hasattr(provider, "__nca_ports__"):
            raise ValueError("native ports already registered")
        setattr(provider, "__nca_ports__", frozen)
        return provider

    return register


def ports(*packages: str) -> dict[str, PortExpert]:
    """The native ports installed packages declare, by module identity, without opening libraries."""
    providers = contributions()
    missing = set(packages).difference(entry.name for entry in providers)
    if missing:
        raise LookupError(f"unknown packages: {sorted(missing)}")
    found: dict[str, PortExpert] = {}
    for entry in providers:
        if packages and entry.name not in packages:
            continue
        for name, port in getattr(entry.load(), "__nca_ports__", {}).items():
            if name in found:
                raise ValueError(f"module {name} has two native ports")
            found[name] = port
    return found
