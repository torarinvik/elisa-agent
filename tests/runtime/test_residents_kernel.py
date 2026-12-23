"""The expert store against the same rules in Python, and its use of memory over a long run."""

from __future__ import annotations

import gc
import resource
import sys
from collections.abc import Callable
from random import Random
from types import SimpleNamespace
from typing import Any

import loader_reference as reference
import pytest

from nca.abi import Contract, Manifest
from nca.loader import ExpertStore, LazyExpert
from nca.planner import Apply


def loader(random: Random, answers: list[bool]) -> Callable[[], Any]:
    """Loads, or fails, as the list says. The two stores ask in the same order."""
    def load() -> Any:
        if answers.pop(0):
            return SimpleNamespace(invoke=lambda: None)
        raise OSError("not there")
    return load


def outcome(act: Callable[[], Any]) -> str:
    try:
        act()
        return ""
    except (OSError, ValueError, MemoryError) as error:
        return type(error).__name__


def seen(store: Any) -> tuple[Any, ...]:
    stats = store.stats
    return (list(store.resident), [size for _, size in store.resident.values()], store.pinned, store.resident_bytes, store.budget,
            stats.loads, stats.evictions, stats.loaded_bytes, stats.peak_bytes, stats.loaded_ids)


@pytest.mark.parametrize("seed", range(300))
def test_stores_match_the_reference(seed: int) -> None:
    random = Random(seed)
    budget = random.choice((None, 0, 5, 12, 30))
    stores = ExpertStore(budget), reference.ExpertStore(budget)
    answers: tuple[list[bool], list[bool]] = ([], [])
    names = [f"m{index}" for index in range(random.randint(1, 8))]
    definitions = []
    for name in names:
        for _ in range(random.choice((1, 1, 2))):
            manifest, size = Manifest(name, "1", Contract((), name)), random.choice((0, 1, 2, 5, 9))
            definitions.append([LazyExpert(manifest, loader(random, held), size, store)  # type: ignore[arg-type]
                                for store, held in zip(stores, answers)])
    for _ in range(60):
        loads = [random.random() < .8 for _ in range(12)]
        for held in answers:
            held[:] = loads
        kind = random.random()
        if kind < .6:
            chosen = random.choice(definitions)
            acts = [lambda store=store, expert=expert: store.acquire(expert) for store, expert in zip(stores, chosen)]
        elif kind < .9:
            route = random.choices(definitions, k=random.randint(1, 4))
            eager = random.random() < .6
            acts = [lambda store=store, side=side: store.prepare(
                Apply(route[0][side], tuple(Apply(expert[side], ()) for expert in route[1:])), eager=eager)
                for side, store in enumerate(stores)]
        else:
            limit = random.choice((None, 0, 5, 12, 30))
            acts = [lambda store=store: setattr(store, "budget", limit) for store in stores]
        assert outcome(acts[0]) == outcome(acts[1])
        assert seen(stores[0]) == seen(stores[1])


def test_a_long_run_keeps_its_memory() -> None:
    store, unit = ExpertStore(20), 1 if sys.platform == "darwin" else 1024

    def turn(first: int) -> None:
        for number in range(first, first + 20_000):
            manifest = Manifest(f"made-{number}", "1", Contract((), "made"))
            LazyExpert(manifest, lambda: SimpleNamespace(invoke=lambda: number), 1 + number % 3, store).invoke()

    turn(0)
    gc.collect()
    held = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * unit
    # What a store remembers of all it loaded grows with the names: about 100 bytes each.
    turn(20_000)
    assert resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * unit - held < 8 << 20
