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
