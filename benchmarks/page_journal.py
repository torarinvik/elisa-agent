"""Advance a durable page history with three channels and a 65-step retention window."""

from __future__ import annotations

from array import array
from collections.abc import Callable
from pathlib import Path
from tempfile import TemporaryDirectory

from nca.memory import PageFrame, PageJournal, Store

CHANNELS = ("events", "notes", "observations")
WINDOW = 65
BATCH = 256
BATCHES = 192
CAPACITY = len(CHANNELS) * WINDOW * 130


def fixture(start: int) -> list[PageFrame]:
    return [
        PageFrame(step, [(name, step, bytes([(step + index) % 256]) * 128,
                          b"k" + bytes([index]))
                         for index, name in enumerate(CHANNELS)],
                  dict.fromkeys(CHANNELS, step - WINDOW + 1))
        for step in range(start, start + BATCH)
    ]


def pack(frames: list[PageFrame]) -> tuple[array[int], array[int], array[int], bytes]:
    clocks, changes, pages = array("q"), array("q"), array("q")
    payload = bytearray()
    for frame in frames:
        for name, address, data, key in frame.rows:
            changes.extend((CHANNELS.index(name), 1, frame.expire[name], len(pages) // 3 + 1))
            payload.extend(data)
            encoded_end = len(payload)
            if key is not None:
                payload.extend(key)
            pages.extend((address, encoded_end, -1 if key is None else len(payload)))
        clocks.extend((frame.clock, len(changes) // 4))
    return clocks, changes, pages, bytes(payload)


def encoded() -> Callable[[], int]:
    """Write batches supplied as packed channel, frame, page and payload buffers."""
    directory = TemporaryDirectory()
    path = Path(directory.name) / "memory.sqlite"
    Store(path, capacity_bytes=CAPACITY).close()
    journal = PageJournal(path)
    inputs = iter([pack(fixture(1 + batch * BATCH)) for batch in range(BATCHES)])

    def run() -> int:
        # Keep the store alive for all samples in the same process.
        frames, changes, pages, payload = next(inputs)
        if journal.write_encoded(CHANNELS, frames, changes, pages, payload) != frames[-2]:
            raise RuntimeError(f"wrong committed clock in {directory.name}")
        return BATCH

    return run


def labeled() -> Callable[[], int]:
    """Write the same history, including recurring conversion from Python frames."""
    directory = TemporaryDirectory()
    path = Path(directory.name) / "memory.sqlite"
    Store(path, capacity_bytes=CAPACITY).close()
    journal = PageJournal(path)
    inputs = iter([fixture(1 + batch * BATCH) for batch in range(BATCHES)])

    def run() -> int:
        frames = next(inputs)
        if journal.write(frames) != frames[-1].clock:
            raise RuntimeError(f"wrong committed clock in {directory.name}")
        return BATCH

    return run


def encoded_reads() -> Callable[[], int]:
    """Read mixed point and range requests from a single durable snapshot."""
    from random import Random

    directory = TemporaryDirectory()
    path = Path(directory.name) / "memory.sqlite"
    store = Store(path, capacity_bytes=2_000_000)
    try:
        store.write([(name, address, bytes([address % 256]) * 128, None)
                     for name in CHANNELS for address in range(3072)], 3072)
        rng = Random(1904)
        requests = [(rng.randrange(len(CHANNELS)), first, first + rng.choice((0, 0, 1, 3, 8)))
                    for first in rng.choices(range(-10, 3090), k=8192)]
        expected_rows = array("q")
        expected_bytes = bytearray()
        for index, (name, first, last) in enumerate(requests):
            for address, encoded in store.read(CHANNELS[name], first, last):
                expected_bytes.extend(encoded)
                expected_rows.extend((index, address, len(expected_bytes)))
    finally:
        store.close()
    journal = PageJournal(path)
    ranges = array("q", (cell for request in requests for cell in request))
    rows = array("q", [-1]) * len(expected_rows)
    payload = bytearray(len(expected_bytes))
    expected = {"clock": 3072, "rows": len(rows) // 3, "bytes": len(payload)}
    assert journal.read_into(CHANNELS, ranges, rows, payload) == expected
    assert rows == expected_rows and payload == expected_bytes
    count = len(requests)

    def run() -> int:
        if journal.read_into(CHANNELS, ranges, rows, payload) != expected:
            raise RuntimeError(f"snapshot counts changed in {directory.name}")
        return count

    return run
