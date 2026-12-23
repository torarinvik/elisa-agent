"""Explicit offline import of SQLite v4 snapshots. Never invoked on store open.

Elisa reads and checks the old store and copies its pages (``native/legacy``), in the kernel ``old_stores``, which links
with SQLite for this.
"""

from __future__ import annotations

import os
import secrets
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
        # A store that was closed has no log beside it, and SQLite need not lock or watch it: it opens some such stores
        # for reading only if it is told so.
        log = source.with_name(source.name + "-wal")
        settled = not log.exists() or not log.stat().st_size
        self._kept = self._call(self._kernel.open_old, source.as_uri() + "?mode=ro" + "&immutable=1" * settled)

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

    def copy(self, path: Path, *, runner: bool, extend: bool, batch: int, budget: int) -> PageReceipt:
        """Compare a present store with this one, and add the pages it does not have yet if ``extend``."""
        receipt: PageReceipt = self._call(self._kernel.copy_old, self._kept, os.fsencode(path.absolute()), runner,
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


def import_sqlite(source: Path, destination: Path, *, workspace: Path,
                  batch_pages: int = 1024, directory_bytes: int = 64 << 20) -> PageReceipt:
    """Copy a consistent v4 snapshot. Supply a dedicated private workspace.

    Keep the source quiescent through cutover. Retry with the same paths.
    The workspace retains the resumable copy until the owner removes it.
    """
    if type(batch_pages) is not int or batch_pages <= 0:
        raise ValueError("batch_pages must be positive")
    path = workspace / "snapshot"
    source = _source_path(source, destination, workspace, path)
    with _opened(source) as old:
        found = old.check()
        if 16 + 40 * found["pages"] > directory_bytes:
            raise BufferError("insufficient migration directory budget")
        if not destination.exists():
            _private(workspace)
            stage = IndexedStore(path, directory_bytes=directory_bytes)
            if not path.exists():
                with TemporaryDirectory(dir=workspace) as temporary:
                    seed = IndexedStore(Path(temporary) / "seed", directory_bytes=directory_bytes)
                    initial = seed.create(secrets.randbits(63) or 1, 1,
                                          [dict(channel=0, address=0, bytes=found["header"])], clock=found["clock"])
                    seed.compact_to(path, initial)
            stage.compact_to(destination, old.copy(path, runner=False, extend=True, batch=batch_pages,
                                                   budget=directory_bytes))
        return old.copy(destination, runner=False, extend=False, batch=batch_pages, budget=directory_bytes)


def import_sqlite_runner(source: Path, destination: Path, *, workspace: Path, upgrade: Path,
                         batch_pages: int = 1024, trust_legacy_configuration: bool = False) -> PageReceipt:
    """Import a stopped runner using the trusted native upgrade executable.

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
            receipt = old.copy(path, runner=True, extend=True, batch=batch_pages, budget=stage._budget)
            if runner["old_checkpoint"]:
                with TemporaryDirectory(dir=destination.parent) as private:
                    subprocess.run([tool, path, Path(private) / "upgrade", destination], check=True, timeout=300)
            else:
                subprocess.run([tool, "--verify", path], check=True, timeout=300)
                stage.compact_to(destination, receipt)
        result = old.copy(destination, runner=True, extend=False, batch=batch_pages, budget=stage._budget)
        subprocess.run([tool, "--verify", destination], check=True, timeout=300)
        return result
