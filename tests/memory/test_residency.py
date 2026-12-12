"""Residency replay against the store's durable paging and edge cases."""

from array import array
from pathlib import Path
from random import Random
from types import ModuleType

import pytest

from nca import native
from nca.memory import Access, Codec, ResidencyReplay, ResidencyReport, Store, WorkingMemory


@pytest.fixture
def residency() -> ModuleType:
    kernel = native.load("residency")
    if kernel is None:
        pytest.skip("native residency kernel unavailable or disabled")
    return kernel


@pytest.mark.parametrize("entries", [None, 0, 1, 9, 64])
def test_replay_matches_durable_working_memory(
        residency: ModuleType, tmp_path: Path, entries: int | None) -> None:
    rng = Random(903)
    channels = {"left": None, "right": None}

    def encode(item: object) -> bytes:
        assert isinstance(item, bytes)
        return item

    codec = Codec(encode, bytes)
    sizes = {(channel, step): rng.choice((0, 1, 2, 5, 24))
             for step in range(32) for channel in channels}
    reads = [rng.choices(list(sizes)[:2 * step + 2], k=7) for step in range(32)]
    budgets = (48, 0, 1, 2, 8, 24, 1000, 0)
    actual = []
    for index, budget in enumerate(budgets):
        store = Store(tmp_path / f"{index}.sqlite", capacity_bytes=100_000)
        try:
            memory = WorkingMemory(channels, store=store, codecs=dict.fromkeys(channels, codec),
                                   resident_bytes=budget, resident_entries=entries, log=300)
            for step, batch in enumerate(reads):
                for channel in channels:
                    memory.write(channel, bytes(sizes[channel, step]))
                memory.flush()
                for channel, address in batch:
                    assert memory.at(channel, address) == bytes(sizes[channel, address])
                memory.advance()
            actual.append(memory.paging.misses)
            trace = tuple(memory.accesses)
        finally:
            store.close()
    replay = ResidencyReplay(sizes, budgets, resident_entries=entries)
    assert replay.run(trace) == ResidencyReport(224, tuple(actual))


def test_replay_cold_reads_empty_inputs_and_zero_byte_pages(residency: ModuleType) -> None:
    zero, large = ("page", 0), ("page", 1)
    replay = ResidencyReplay({zero: 0, large: 8}, (0, 7, 8, 0))
    trace = array("q", [0, 0, ~1, 0, 1, 1])
    expected = ResidencyReport(5, (4, 4, 1, 4))
    assert replay.run_encoded(memoryview(trace)) == expected
    accesses = (Access(0, *(zero if token == 0 else large), None, True, wrote=token < 0)
                for token in trace)
    assert replay.run(accesses) == expected
    assert replay.run(()) == ResidencyReport(0, (0, 0, 0, 0))
    assert ResidencyReplay({}, (0,)).run(()) == ResidencyReport(0, (0,))
    assert ResidencyReplay({zero: 0, large: 8}, ()).run_encoded(trace) == ResidencyReport(5, ())


def test_replay_keeps_full_width_byte_accounting(residency: ModuleType) -> None:
    largest = 2**63 - 1
    replay = ResidencyReplay({("page", 0): largest - 2, ("page", 1): 2},
                             (largest - 2, largest - 1, largest))
    assert replay.run_encoded(array("q", [~0, ~1, 0, 1])) == ResidencyReport(2, (2, 2, 0))


@pytest.mark.parametrize(("sizes", "trace", "budgets"), [
    ((-1,), (0,), (1,)),
    ((2**63 - 1, 1), (0,), (1,)),
    ((1,), (0, 1), (1,)),
    ((1,), (0, -(2**63)), (1,)),
    ((1,), (0,), (-1,)),
    ((1,), (0,), (2, 1)),
])
def test_native_invalid_trace_leaves_output_untouched(
        residency: ModuleType, sizes: tuple[int, ...], trace: tuple[int, ...],
        budgets: tuple[int, ...]) -> None:
    misses = array("q", [-1]) * len(budgets)
    with pytest.raises(residency.ResidencyError):
        residency.replay(array("q", sizes), array("q", trace), array("q", budgets), misses)
    assert list(misses) == [-1] * len(budgets)


def test_replay_requires_native_engine(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NCA_NATIVE", "0")
    with pytest.raises(ImportError, match="residency"):
        ResidencyReplay({}, ())


def test_packed_hindsight_matches_log_with_rewrites_and_first_reads(residency: ModuleType) -> None:
    from nca.memory import hindsight, hindsight_into

    keys = [("a", 0), ("b", 0), ("c", 1), ("unused", 9)]
    written = array("q", (address for _, address in keys))
    rng = Random(937)
    for length in (0, 1, 5, 20, 500):
        steps = array("q", (1 + index // 4 for index in range(length)))
        trace = array("q", (rng.choice((0, 1, 2, 1, 0, ~0, ~2)) for _ in steps))
        log = [Access(step, *keys[token if token >= 0 else ~token], None, False, token < 0)
               for step, token in zip(steps, trace)]
        end = length + 2
        expected = list(hindsight(log, end))
        output = array("q", [-1]) * (9 * length)
        count = hindsight_into(written, steps, trace, end, output)
        assert count == len(expected)
        for index, lesson in enumerate(expected):
            row = output[9 * index:9 * (index + 1)]
            use = lesson.use
            assert list(row) == [use.written, use.reads, *use.last, *([0] * (4 - len(use.last))),
                                 lesson.since, lesson.wait, int(lesson.known)]
        assert all(value == -1 for value in output[9 * count:])


@pytest.mark.parametrize(("times", "codes", "end", "capacity"), [
    ([0, 1], [0, 1], 2, 18), ([0, 1], [0, -(2**63)], 2, 18), ([1, 0], [0, 0], 2, 18),
    ([0, 1], [0, 0], 0, 18), ([0], [0, 0], 2, 18), ([0, 1], [0, 0], 2, 17),
])
def test_hindsight_rejects_invalid_trace_before_writing(
        residency: ModuleType, times: list[int], codes: list[int], end: int, capacity: int) -> None:
    from nca.memory import hindsight_into

    output = array("q", [-1]) * capacity
    with pytest.raises(residency.ResidencyError):
        hindsight_into(array("q", [0]), array("q", times), array("q", codes), end, output)
    assert output == array("q", [-1]) * capacity
