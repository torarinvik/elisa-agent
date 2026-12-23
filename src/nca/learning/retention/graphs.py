"""Graphs of learned parts, walked and read by the kernel ``graphs`` (§36.11, §36.34, §36.55)."""

from collections.abc import Callable, Sequence
from typing import Any

from nca import native
from nca.abi import Module

Scopes = tuple[tuple[Module, ...], ...]


def keep_graph(roots: Sequence[Module], parts: Callable[[Module], tuple[Module, ...]],
               keep: Callable[[Module, list[Any]], Any]) -> list[Any]:
    """Have every node that ``roots`` are made of kept once, after its parts and these in their order.

    ``keep`` is given a node and what its parts were kept as. The answer has what each root was kept as."""
    caller = parts, keep, (ValueError, "acquired model graph contains a cycle")
    kept: list[Any] = []
    native.required("graphs").keep_graph(caller, tuple(roots), [], {}, {}, kept)
    return kept


def chosen_exports(kind: str, dependencies: Scopes, indices: Sequence[int], count: int = -1) -> list[Any]:
    """The export of each scope that ``indices`` names, ``count`` of them unless that is below nought."""
    chosen: list[Any] = []
    native.required("graphs").chosen_exports(
        tuple(map(tuple, dependencies)), tuple(indices), count, int,
        (ValueError, f"{kind} needs aligned dependency scopes and export positions"),
        (ValueError, f"invalid {kind} export position"), chosen)
    return chosen
