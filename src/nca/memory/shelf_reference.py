"""The kernel's functions for shelves of files in Python alone, for ``NCA_NATIVE=0`` and for comparison with it.

One process at a time may write a shelf here; the kernel lets processes take turns.
"""
from __future__ import annotations

import hashlib
import json
import os
from collections import OrderedDict
from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import TypedDict

import numpy as np


class ShelfError(RuntimeError):
    """What the kernel raises, with the same names of variants."""

    def __init__(self, variant: str) -> None:
        super().__init__(variant)
        self.variant = variant


class KeyFileError(ShelfError):
    """The same for files of keys."""


class Asked(TypedDict):
    number: int
    held: bool
    gone: list[int]


class ShelfNames(TypedDict):
    texts: bytes
    ends: list[int]


def _listed(names: Iterable[str]) -> ShelfNames:
    listed = ShelfNames(texts=b"", ends=[])
    for name in names:
        listed["texts"] += name.encode()
        listed["ends"].append(len(listed["texts"]))
    return listed


def _lines(path: Path, size: int) -> list[str]:
    """The whole lines behind the first ``size`` bytes; a line without its end does not count."""
    if not path.exists():
        return []
    tail = path.read_bytes()[size:]
    return tail[:tail.rfind(b"\n") + 1].decode().split("\n")[:-1]


def _append(path: Path, size: int, line: str) -> int:
    """Put a line behind the first ``size`` bytes and return how many there are then."""
    data = line.encode() + b"\n"
    with path.open("ab") as log:
        log.truncate(size)
        log.write(data)
        log.flush()
        os.fsync(log.fileno())
    return size + len(data)


@dataclass
class _Shelf:
    folder: Path
    ending: str
    room: int
    logged: bool
    size: int = 0
    loads: int = 0
    made: int = 0
    numbers: dict[str, int] = field(default_factory=dict)
    readings: dict[str, list[str]] = field(default_factory=dict)
    held: OrderedDict[str, int] = field(default_factory=OrderedDict)

    @property
    def log(self) -> Path:
        return self.folder / "index.log"

    def number(self, name: str) -> int:
        if name not in self.numbers:
            self.numbers[name] = self.made
            self.made += 1
        return self.numbers[name]


def open_shelf(folder: bytes, ending: str, room: int, logged: bool) -> _Shelf:
    return _Shelf(Path(os.fsdecode(folder)), ending, room, logged)


def shelf_refresh(kept: _Shelf) -> None:
    for line in _lines(kept.log, kept.size):
        try:
            event, name, *reads = json.loads(line)
            if event == "add":
                kept.number(name)
            elif event == "remove":
                kept.held.pop(name, None)
                del kept.numbers[name]
            elif event == "register":
                kept.readings[name] = [read for read in reads[0] if kept.numbers[read] >= 0]
            else:
                del kept.readings[name]
        except (ValueError, KeyError, IndexError, TypeError):
            raise ShelfError("Damaged") from None
        kept.size += len(line.encode()) + 1


def _record(kept: _Shelf, *entry: object) -> None:
    kept.size = _append(kept.log, kept.size, json.dumps(entry))


def shelf_path(kept: _Shelf, name: bytes, fresh: bool) -> bytes:
    file = hashlib.sha256(name).hexdigest()[:32] + (".new" if fresh else kept.ending)
    return os.fsencode(kept.folder / file) + b"\0"


def _file(kept: _Shelf, name: bytes, fresh: bool = False) -> Path:
    return Path(os.fsdecode(shelf_path(kept, name, fresh)[:-1]))


def shelf_number(kept: _Shelf, name: bytes) -> int:
    return kept.numbers.get(name.decode(), -1)


def shelf_stands(kept: _Shelf, name: bytes) -> bool:
    return _file(kept, name).exists()


def shelf_place(kept: _Shelf, name: bytes) -> None:
    fresh = _file(kept, name, fresh=True)
    if not fresh.exists():
        raise ShelfError("File")
    with fresh.open("r+b") as written:
        os.fsync(written.fileno())
    os.replace(fresh, _file(kept, name))


def shelf_add(kept: _Shelf, name: bytes) -> None:
    shelf_refresh(kept)
    if shelf_number(kept, name) >= 0:
        raise ShelfError("Known")
    shelf_place(kept, name)
    _record(kept, "add", name.decode())
    kept.number(name.decode())


def shelf_remove(kept: _Shelf, name: bytes) -> int:
    shelf_refresh(kept)
    text = name.decode()
    if text not in kept.numbers:
        raise ShelfError("Unknown")
    if any(text in reads for reads in kept.readings.values()):
        raise ShelfError("Read")
    _record(kept, "remove", text)
    kept.held.pop(text, None)
    _file(kept, name).unlink(missing_ok=True)
    return kept.numbers.pop(text)


def shelf_register(kept: _Shelf, expert: bytes, reads: bytes, ends: Sequence[int]) -> None:
    shelf_refresh(kept)
    names = [reads[start:end].decode() for start, end in zip((0, *ends), ends, strict=False)]
    if expert.decode() in kept.readings:
        raise ShelfError("Known")
    if any(name not in kept.numbers for name in names):
        raise ShelfError("Unknown")
    _record(kept, "register", expert.decode(), names)
    kept.readings[expert.decode()] = names


def shelf_forget(kept: _Shelf, expert: bytes) -> None:
    shelf_refresh(kept)
    if expert.decode() not in kept.readings:
        raise ShelfError("Unknown")
    _record(kept, "forget", expert.decode())
    del kept.readings[expert.decode()]


def shelf_ask(kept: _Shelf, name: bytes) -> Asked:
    if kept.logged and shelf_number(kept, name) < 0:
        shelf_refresh(kept)
    if shelf_number(kept, name) < 0 and (kept.logged or not shelf_stands(kept, name)):
        raise ShelfError("Unknown")
    return shelf_keep(kept, name)


def shelf_keep(kept: _Shelf, name: bytes) -> Asked:
    text = name.decode()
    asked = Asked(number=kept.number(text), held=text in kept.held, gone=[])
    kept.loads += not asked["held"]
    kept.held[text] = asked["number"]
    kept.held.move_to_end(text)
    while len(kept.held) > kept.room:
        gone, number = kept.held.popitem(last=False)
        asked["gone"].append(number)
        if not kept.logged:
            del kept.numbers[gone]
    return asked


def shelf_release(kept: _Shelf, number: int) -> None:
    for name in [name for name, held in kept.held.items() if held == number]:
        del kept.held[name]
        if not kept.logged:
            del kept.numbers[name]


def shelf_loads(kept: _Shelf) -> int:
    return kept.loads


def shelf_held(kept: _Shelf) -> ShelfNames:
    return _listed(kept.held)


def shelf_names(kept: _Shelf) -> ShelfNames:
    return _listed(kept.numbers)


def shelf_reading(kept: _Shelf, expert: bytes) -> ShelfNames:
    if expert.decode() not in kept.readings:
        raise ShelfError("Unknown")
    return _listed(kept.readings[expert.decode()])


def shelf_readers(kept: _Shelf, name: bytes) -> ShelfNames:
    return _listed(expert for expert, reads in kept.readings.items() if name.decode() in reads)


def shelf_most_read(kept: _Shelf, count: int) -> ShelfNames:
    readers = dict.fromkeys(kept.numbers, 0)
    for reads in kept.readings.values():
        for name in reads:
            readers[name] += 1
    return _listed([name for name in sorted(readers, key=lambda name: -readers[name]) if readers[name]][:count])


@dataclass
class _Keys:
    keys: Path
    log: Path
    width: int
    size: int = 0
    names: list[str] = field(default_factory=list)


def open_keys(keys: bytes, names: bytes, width: int) -> _Keys:
    return _Keys(Path(os.fsdecode(keys[:-1])), Path(os.fsdecode(names[:-1])), width)


def keys_refresh(kept: _Keys) -> int:
    for line in _lines(kept.log, kept.size):
        try:
            name = json.loads(line)
        except ValueError:
            raise KeyFileError("Name") from None
        kept.names.append(name)
        kept.size += len(line.encode()) + 1
    return len(kept.names)


def keys_add(kept: _Keys, name: bytes, key: np.ndarray) -> int:
    keys_refresh(kept)
    with kept.keys.open("ab") as keys:
        keys.truncate(4 * kept.width * len(kept.names))
        keys.write(np.asarray(key, np.float32).tobytes())
        keys.flush()
        os.fsync(keys.fileno())
    kept.size = _append(kept.log, kept.size, json.dumps(name.decode()))
    kept.names.append(name.decode())
    return len(kept.names)


def keys_nearest(kept: _Keys, query: np.ndarray, count: int) -> ShelfNames:
    if not kept.names:
        return _listed([])
    keys = np.memmap(kept.keys, np.float32, "r", shape=(len(kept.names), kept.width)).astype(np.float64)
    apart = ((keys - np.asarray(query, np.float64)) ** 2).sum(1)
    return _listed(kept.names[place] for place in np.argsort(apart, kind="stable")[:count])
