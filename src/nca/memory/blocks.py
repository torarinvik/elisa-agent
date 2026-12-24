"""A library of blocks that are added and never changed, read a few at a time, and found by key (§66).

A block is whatever the host makes of an input; the frame gives a block a name and no meaning, and never
looks inside one. Blocks live in a folder, written and read back by two functions the host supplies, and
at most a stated number are held in memory at once. An expert is registered by the names of the blocks
it reads, so that a block is taken away only when no expert reads it (§66.3). Since a block that has a
name keeps it, every expert's reading is what it was when the expert was made, whatever is added after
(§66.2). ``join`` makes a new expert from teaching the host supplies, trying a block of its own alone and
beside the best of the blocks offered. What the library records is appended to a log, so that adding to a large library costs what adding
to a small one does. ``KeyIndex`` holds a vector for each name in a file read in place and gives the names
nearest a query; ``PartStore`` holds parts that do change, such as an expert with the state of its teaching,
loaded when used and written back.

The books are kept in Elisa; Python holds the blocks. What is
added is on the disk when the call returns, and what a killed writer left half done is not seen again.
"""
from __future__ import annotations

import os
from array import array
from collections.abc import Callable, Mapping, Sequence
from functools import partial
from itertools import accumulate, pairwise
from pathlib import Path
from typing import Any, NoReturn

import numpy as np

from nca import native

_NO_LOSS = "the loss of a reading must be a number"


def _texts(names: Mapping[str, Any]) -> tuple[str, ...]:
    """Names that the kernel gives one after another, with where each ends."""
    texts = bytes(names["texts"])
    return tuple(texts[start:end].decode() for start, end in pairwise((0, *names["ends"])))


class _Shelf:
    """Files under names in a folder, written and read back by the host, of which a stated number are held."""

    def __init__(self, folder: Path, save: Callable[[object, Path], None], load: Callable[[Path], object],
                 resident: int, ending: str, logged: bool) -> None:
        self.folder, self.resident = Path(folder), resident
        self._save, self._load = save, load
        self.folder.mkdir(parents=True, exist_ok=True)
        self._kernel = native.required("shelves")
        self._shelf = self._kernel.open_shelf(os.fsencode(self.folder), ending, resident, logged)
        self._objects: dict[int, object] = {}

    def _path(self, name: str, fresh: bool = False) -> Path:
        return Path(os.fsdecode(bytes(self._kernel.shelf_path(self._shelf, name.encode(), fresh))[:-1]))

    def _written(self, name: str, held: object) -> None:
        self._save(held, self._path(name, fresh=True))

    def _hold(self, asked: Mapping[str, Any], held: object) -> None:
        for number in asked["gone"]:
            self._objects.pop(number, None)
        self._objects[asked["number"]] = held

    def _get(self, name: str) -> object:
        try:
            asked = self._kernel.shelf_ask(self._shelf, name.encode())
        except self._kernel.ShelfError as error:
            self._refuse(error, name)
        number = asked["number"]
        if not (asked["held"] and number in self._objects):
            for gone in asked["gone"]:
                self._objects.pop(gone, None)
            try:
                self._objects[number] = self._load(self._path(name))
            except BaseException:
                self._kernel.shelf_release(self._shelf, number)
                raise
        return self._objects[number]

    def _refuse(self, error: Exception, name: str) -> NoReturn:
        """Raise what a refusal means to the caller."""
        match getattr(error, "variant", None):
            case "Unknown":
                raise KeyError(name) from None
            case "Known":
                raise ValueError("this name is taken, and what is recorded under one is not changed") from None
            case "Read":
                raise ValueError("an expert reads this block; taking it away would leave it without an output") from None
            case "Damaged":
                raise ValueError(f"{self.folder} holds a log that no library wrote") from None
            case "Name":
                raise ValueError("a name must be text that UTF-8 can hold") from None
            case _:
                raise OSError(f"the files in {self.folder} could not be read or written") from error

    def held(self) -> tuple[str, ...]:
        """The names of what is now in memory, the one used longest ago first."""
        return _texts(self._kernel.shelf_held(self._shelf))


class BlockLibrary(_Shelf):
    """Named blocks kept in a folder, loaded when read and let go when more than ``resident`` are held."""

    def __init__(self, folder: Path, save: Callable[[object, Path], None], load: Callable[[Path], object],
                 resident: int = 8) -> None:
        if resident < 1:
            raise ValueError("at least one block must be allowed in memory")
        super().__init__(folder, save, load, resident, ".block", True)
        self._do(self._kernel.shelf_refresh, "")

    def _do(self, function: Callable[..., Any], name: str, *arguments: object) -> Any:
        try:
            return function(self._shelf, *arguments)
        except self._kernel.ShelfError as error:
            self._refuse(error, name)

    def __contains__(self, name: str) -> bool:
        return self._kernel.shelf_number(self._shelf, name.encode()) >= 0

    @property
    def loads(self) -> int:
        """How often a block was asked for that was not held."""
        return self._kernel.shelf_loads(self._shelf)

    def names(self) -> tuple[str, ...]:
        """The names that have a block, in the order they were added."""
        return _texts(self._kernel.shelf_names(self._shelf))

    def add(self, name: str, block: object) -> None:
        """Add a block at a name that has none; a name that has a block keeps it (§66.1)."""
        if name in self:
            raise ValueError("this name already has a block, and a block is not changed once added")
        self._written(name, block)
        self._do(self._kernel.shelf_add, name, name.encode())

    def get(self, name: str) -> object:
        """The block at a name, loaded if it is not held; the block least lately read is let go for it."""
        return self._get(name)

    def read(self, reads: Sequence[str], given: object) -> list[object]:
        """What each block of a reading makes of an input, in the reading's order (§66.1)."""
        if len(reads) > self.resident:
            raise ValueError("a reading names more blocks than may be held at once")
        return [self.get(name)(given) for name in reads]  # type: ignore[operator]

    def register(self, expert: str, reads: Sequence[str]) -> None:
        """Record which blocks an expert reads; an expert's reading is set once."""
        self._do(self._kernel.shelf_register, next((name for name in reads if name not in self), expert),
                 expert.encode(), *_joined(reads))

    def reading(self, expert: str) -> tuple[str, ...]:
        """The blocks an expert was registered as reading."""
        return _texts(self._do(self._kernel.shelf_reading, expert, expert.encode()))

    def forget(self, expert: str) -> None:
        """Drop an expert's record, so that the blocks only it read may be taken away."""
        self._do(self._kernel.shelf_forget, expert, expert.encode())

    def readers(self, name: str) -> tuple[str, ...]:
        """The experts registered as reading a block."""
        return _texts(self._kernel.shelf_readers(self._shelf, name.encode()))

    def most_read(self, count: int) -> tuple[str, ...]:
        """The blocks read by the most experts, most read first: a block many read may help one unlike it."""
        return _texts(self._kernel.shelf_most_read(self._shelf, count))

    def remove(self, name: str) -> None:
        """Take a block away, which is refused while any expert reads it (§66.3)."""
        self._objects.pop(self._do(self._kernel.shelf_remove, name, name.encode()), None)


def _joined(names: Sequence[str]) -> tuple[bytes, array[int]]:
    """Names one after another, and where each ends."""
    texts = [name.encode() for name in names]
    return b"".join(texts), array("q", accumulate(map(len, texts)))


def choose(losses: Mapping[str, float], own: str) -> str:
    """The reading of least held-back loss, the expert's own kept where none is strictly better (§66.4)."""
    readings = (own, *losses)
    kernel = native.required("shelves")
    try:
        return readings[kernel.least_lost(array("d", (losses[reading] for reading in readings)))]
    except kernel.JoiningError:
        raise ValueError(_NO_LOSS) from None


def shortlist(library: BlockLibrary, index: KeyIndex, key: np.ndarray, near: int, read: int) -> tuple[str, ...]:
    """The blocks worth trying for a key: those nearest it, then those most experts read, each once.

    How many are tried is set by ``near`` and ``read`` and not by how many the library holds.
    """
    return index._shortlist(library, key, near, read)


def admit(library: BlockLibrary, expert: str, block: object, readings: Mapping[str, tuple[Sequence[str], float]],
          own: str) -> tuple[str, ...]:
    """Keep the reading of least held-back loss for a new expert, add its block and record what it reads (§66.4).

    ``readings`` gives, for each reading tried, the earlier blocks it reads and its loss; ``own`` names the
    reading of the new block alone. The block is added under the expert's name and read last.
    """
    kept = choose({name: loss for name, (_, loss) in readings.items()}, own)
    reads = (*readings[kept][0], expert)
    library.add(expert, block)
    library.register(expert, reads)
    return reads


def join(library: BlockLibrary, expert: str, teach: Callable[[Sequence[str], bool], tuple[object, float, object]],
         offered: Sequence[str] = (), read: int = 2) -> tuple[tuple[str, ...], object, dict[str, float]]:
    """Make a new expert from the host's teaching, with the reading of least held-back loss (§66.4).

    ``teach(reads, new)`` teaches whatever the host puts on top of the blocks named, beside a new block if
    ``new``, and returns that block (nothing if none), the loss on what it held back, and the rest of what it
    made. A block of the expert's own is taught first. Each block offered that the library holds is then
    tried alone, without a new block; the ``read`` of them with least loss are read beside a second new
    block, and of the two readings the one kept is admitted. What the expert reads, the rest of what the
    host made for that reading, and each reading's loss are returned. No block already held is changed.
    """
    if expert in library:
        raise ValueError("this name already has a block, and a block is not changed once added")
    made: list[tuple[object, float, object]] = []
    known = library._kernel.shelf_known(library._shelf, *_joined(offered))
    kept = library._kernel.taught(known["texts"], known["ends"], read, teach, made, (ValueError, _NO_LOSS))
    reads = (*_texts(kept["names"]), expert)
    block, _, rest = made[kept["teaching"]]
    library.add(expert, block)
    library.register(expert, reads)
    return reads, rest, {name: loss for name, (_, loss, _) in zip(("own", "beside"), (made[0], *made[1:][-1:]))}


class KeyIndex:
    """A vector for each name, kept in a file that is read in place; the names nearest a query are given."""

    def __init__(self, folder: Path, width: int) -> None:
        self.folder, self.width = Path(folder), width
        self.folder.mkdir(parents=True, exist_ok=True)
        self._kernel = native.required("shelves")
        paths = (os.fsencode(self.folder / name) + b"\0" for name in ("keys.f32", "keys.names"))
        self._keys = self._kernel.open_keys(*paths, width)
        self._count = self._do(self._kernel.keys_refresh)

    def _do(self, function: Callable[..., Any], *arguments: object) -> Any:
        try:
            return function(self._keys, *arguments)
        except self._kernel.KeyFileError as error:
            if getattr(error, "variant", None) == "File":
                raise OSError(f"the files in {self.folder} could not be read or written") from error
            raise ValueError(f"{self.folder} holds a name that is not text") from None

    def __len__(self) -> int:
        return self._count

    def _vector(self, values: np.ndarray) -> np.ndarray:
        vector = np.ascontiguousarray(values, np.float32)
        if vector.shape != (self.width,):
            raise ValueError("a key must be a vector of the index's width")
        return vector

    def add(self, name: str, key: np.ndarray) -> None:
        """Give a name its key, which it keeps."""
        self._count = self._do(self._kernel.keys_add, name.encode(), self._vector(key))

    def nearest(self, query: np.ndarray, count: int) -> tuple[str, ...]:
        """The names whose keys are nearest a query, nearest first."""
        return _texts(self._do(self._kernel.keys_nearest, self._vector(query), count))

    def _shortlist(self, library: BlockLibrary, key: np.ndarray, near: int, read: int) -> tuple[str, ...]:
        return _texts(self._do(partial(self._kernel.shelf_shortlist, library._shelf), self._vector(key), near, read))


class PartStore(_Shelf):
    """Named parts that change, kept in a folder: loaded when used, written back, a stated number held."""

    def __init__(self, folder: Path, save: Callable[[object, Path], None], load: Callable[[Path], object],
                 resident: int = 8) -> None:
        if resident < 1:
            raise ValueError("at least one part must be allowed in memory")
        super().__init__(folder, save, load, resident, ".part", False)

    def __contains__(self, name: str) -> bool:
        return (self._kernel.shelf_number(self._shelf, name.encode()) >= 0
                or self._kernel.shelf_stands(self._shelf, name.encode()))

    def put(self, name: str, part: object) -> None:
        """Write a part to its file, whole or not at all, and hold it."""
        self._written(name, part)
        try:
            self._kernel.shelf_place(self._shelf, name.encode())
        except self._kernel.ShelfError as error:
            self._refuse(error, name)
        self._hold(self._kernel.shelf_keep(self._shelf, name.encode()), part)

    def get(self, name: str) -> object:
        """The part at a name, loaded if it is not held; the part least lately used is let go for it."""
        return self._get(name)
