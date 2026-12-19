"""Search two-step routes with the unary flip from tests/native/ports.elisa.

Each target has two examples. Half require two flips through an intermediate
type. The rest disagree on the second example, forcing a failed decomposition.
"""

import os
from array import array
from collections.abc import Callable
from pathlib import Path

from nca.abi import Contract, Manifest
from nca.learning.native_search import NativeEnumeration, NativeWitnessLibrary


class _Flip:
    def __init__(self, source: str, target: str) -> None:
        self.manifest = Manifest(f"bench.flip.{target}", "1", Contract((source,), target),
                                 effects=frozenset(), witness="bench:inverse")

    def invoke(self, *inputs: object) -> object:
        raise AssertionError("witness search must use the native step")


def composed() -> tuple[Callable[[], int], Callable[[], None]]:
    return _composed(None)


def composed_zero_room() -> tuple[Callable[[], int], Callable[[], None]]:
    return _composed(0)


def fit_zero_room() -> tuple[Callable[[], int], Callable[[], None]]:
    return _composed(0, fit=True)


def enumeration() -> tuple[Callable[[], int], Callable[[], None]]:
    return _composed(None, enumerate_routes=True)


def enumeration_zero_room() -> tuple[Callable[[], int], Callable[[], None]]:
    return _composed(0, enumerate_routes=True)


def _composed(room: int | None, *, fit: bool = False,
              enumerate_routes: bool = False) -> tuple[Callable[[], int], Callable[[], None]]:
    library = Path(os.environ["NCA_BENCH_PORT_EXPERT"])
    implementation = NativeEnumeration if enumerate_routes else NativeWitnessLibrary
    search = implementation(
        [_Flip("source", "middle"), _Flip("middle", "target")], [library, library],
        Contract(("source",), "target"), types=("source", "middle", "target"))
    count = 512
    values = b"".join(bytes((i, i, 255 - i, (255 - i) ^ (i % 2))) for i in range(256)) * 2
    ends = array("q", range(1, len(values) + 1))
    targets = array("q", range(2, 2 * count + 1, 2))
    expected = (array("q", [1, 0, -1]) * (count // 2),
                array("q", (3 * (index // 2 + 1) for index in range(count))))
    result: tuple[array, array]

    def run() -> int:
        nonlocal result
        if isinstance(search, NativeEnumeration):
            routes, offsets, _ = search.search(values, ends, targets, max_size=3,
                                                max_work=64, value_room=1, room=room)
            result = routes, offsets
        elif fit:
            routes, offsets, _ = search.fit(values, ends, targets, max_depth=3,
                                           max_expansions=32, max_work=64, room=room)
            result = routes, offsets
        else:
            result = search.search(values, ends, targets, depth=3, expansions=32, room=room)
        return count

    def check() -> None:
        if result != expected:
            raise AssertionError("unexpected composed witness routes or target boundaries")

    return run, check
