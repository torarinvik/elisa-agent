"""Explicit offline import of stores of the earlier format, SQLite databases. Never invoked on store open.

Elisa reads and checks the old store and copies its pages (``native/legacy``), in the kernel ``old_stores``, which links
with SQLite for this.
"""

from __future__ import annotations

import os
import subprocess
from collections.abc import Iterator
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Any

from nca.memory.indexed import IndexedStore, PageReceipt
from nca.native import required

_FAULTS = ("", "expected dedicated runner page channels", "runner import cannot discard pins or keys",
           "expected one runner configuration", "runner checkpoint does not match clock")


class _OldStore:
    """An old store as it was when it was opened, for as long as it is open."""

    def __init__(self, source: Path) -> None:
        self._kernel = required("old_stores")
        self._kept = self._call(self._kernel.open_old, os.fsencode(source), b"records")

    def _call(self, function: Any, *arguments: Any) -> Any:
        try:
            return function(*arguments)
        except self._kernel.RootError as error:
            IndexedStore._raise(error.variant)
            raise

    def close(self) -> None:
        self._kernel.close_old(self._kept)

    def check(self) -> dict[str, Any]:
        """Read all of the store, and tell its clock, its own page and how many pages it has."""
        self._call(self._kernel.check_old, self._kept)
        return dict(self._kernel.old_summary(self._kept))

    def runner(self) -> dict[str, Any]:
        """What keeps the store from being a runner's, and what a runner's copy is known by."""
        return dict(self._call(self._kernel.runner_summary, self._kept))

    def copy(self, path: Path, *, extend: bool, batch: int, budget: int) -> PageReceipt:
        """Compare a runner's store with this one, and add the pages it does not have yet if ``extend``."""
        receipt: PageReceipt = self._call(self._kernel.copy_runner, self._kept, os.fsencode(path.absolute()),
                                          extend, batch, budget)
        return receipt


@contextmanager
def _opened(source: Path) -> Iterator[_OldStore]:
    store = _OldStore(source)
    try:
        yield store
    finally:
        store.close()


def _source_path(source: Path, destination: Path, workspace: Path, path: Path) -> Path:
    source = source.resolve()
    reserved = {source.with_name(source.name + suffix) for suffix in ("", "-wal", "-shm", "-journal")}
    if (destination.is_symlink() or path.is_symlink() or path.resolve() == destination.resolve()
            or any(item.resolve() in reserved for item in (workspace, path, destination))):
        raise ValueError("migration paths must be separate from each other and SQLite files")
    return source


def _private(workspace: Path) -> None:
    workspace.mkdir(mode=0o700, exist_ok=True)
    info = workspace.stat()
    if workspace.is_symlink() or info.st_mode & 0o077 or info.st_uid != os.getuid():
        raise PermissionError("migration requires an owner-only workspace")


def import_sqlite(source: str | Path, destination: str | Path, *, channel: str = "records",
                  legacy_cursor: int | None = None, batch_pages: int = 1024,
                  directory_bytes: int = 64 << 20) -> PageReceipt:
    """Bring a store of the earlier format, of any of its versions, into a file of its own.

    The old file is only read; let nobody write to it meanwhile. The new one appears when it is whole. Until then the copy
    lies beside it under the name with ``.importing`` behind it, and an import that was cut short goes on from there.
    Importing the same file again finds the store that is there, also one that was written to since, and changes nothing.

    Versions 1 and 2 had records alone, which come to the channel named. Version 1 did not keep the highest position it
    ever gave a record, removed ones included: ``legacy_cursor`` has to say it, so that none is given twice.
    """
    if type(batch_pages) is not int or batch_pages <= 0:
        raise ValueError("batch_pages must be positive")
    kernel = required("old_stores")
    # A link in the way to a file must not hide that it is the old store's own.
    paths = [os.fsencode(path) for path in (Path(source).resolve(), Path(destination).parent.resolve() / Path(destination).name)]
    try:
        receipt: PageReceipt = kernel.import_old(*paths, channel.encode(), batch_pages, directory_bytes,
                                                 legacy_cursor)["receipt"]
    except kernel.RootError as error:
        IndexedStore._raise(error.variant)
        raise
    return receipt


def import_sqlite_runner(source: Path, destination: Path, *, workspace: Path, upgrade: Path,
                         batch_pages: int = 1024, trust_legacy_configuration: bool = False) -> PageReceipt:
    """Import a stopped runner's store using the trusted native upgrade executable.

    A version-one checkpoint needs independent confirmation that the stored
    configuration is original. Reuse the same private workspace on retry.
    """
    if type(batch_pages) is not int or batch_pages <= 0:
        raise ValueError("batch_pages must be positive")
    path = workspace / "runner"
    source = _source_path(source, destination, workspace, path)
    tool = upgrade.resolve(strict=True)
    with _opened(source) as old:
        found, runner = old.check(), old.runner()
        if runner["fault"]:
            raise ValueError(_FAULTS[runner["fault"]])
        if runner["old_checkpoint"] and trust_legacy_configuration is not True:
            raise ValueError("confirm the original legacy configuration before upgrading")
        stage = IndexedStore(path)
        if not destination.exists():
            _private(workspace)
            if not path.exists():
                stage.create(runner["identity"], 1, [], clock=found["clock"])
            receipt = old.copy(path, extend=True, batch=batch_pages, budget=stage._budget)
            if runner["old_checkpoint"]:
                with TemporaryDirectory(dir=destination.parent) as private:
                    subprocess.run([tool, path, Path(private) / "upgrade", destination], check=True, timeout=300)
            else:
                subprocess.run([tool, "--verify", path], check=True, timeout=300)
                stage.compact_to(destination, receipt)
        result = old.copy(destination, extend=False, batch=batch_pages, budget=stage._budget)
        subprocess.run([tool, "--verify", destination], check=True, timeout=300)
        return result
