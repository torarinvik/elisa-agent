"""Explicit offline import of SQLite v4 snapshots. Never invoked on store open."""

from __future__ import annotations

import hashlib
import os
import secrets
import sqlite3
import struct
from array import array
from collections.abc import Iterator
from contextlib import closing
from itertools import islice
from pathlib import Path
from tempfile import TemporaryDirectory

from nca.memory.indexed import IndexedStore, PageChange, PageLookup, PageReceipt, StoreConflict
from nca.memory.records import _decode

_MAGIC = b"NCAIMP01"


def _natural(value: int) -> int:
    if type(value) is not int or value < 0:
        raise ValueError("invalid SQLite memory counter or address")
    return value


def _check_record(db: sqlite3.Connection, channel: str, address: int, data: bytes,
                  reference: str) -> int:
    record = _decode(data)
    if record.ref != reference or address == 0:
        raise ValueError("invalid record digest or position")
    for parent in set(record.parents):
        row = db.execute(
            "SELECT e.address, e.encoded FROM parents p JOIN entries e "
            "ON e.channel=p.channel AND e.ref=p.parent "
            "WHERE p.channel=? AND p.parent=? AND p.child=?", (channel, parent, reference)
        ).fetchone()
        if row is None or row[0] >= address:
            raise ValueError("missing or unordered record parent")
        if parent == record.supersedes and _decode(row[1]).type_id != record.type_id:
            raise ValueError("supersession changes record type")
    return len(set(record.parents))


def _pages(db: sqlite3.Connection) -> Iterator[PageChange]:
    channels = db.execute("SELECT name, position, used, entries, kind FROM channels ORDER BY name")
    count = charged = edges = 0
    for number, (name, position, used, entries, kind) in enumerate(channels, 1):
        tag = (None, "pages", "records").index(kind)
        catalog = struct.pack("<BQQQ", tag, _natural(position), _natural(used), _natural(entries))
        yield dict(channel=0, address=number, bytes=catalog + name.encode())
        size = rows = 0
        values = db.execute("SELECT address, encoded, ref, key, pinned FROM entries "
                            "WHERE channel=? ORDER BY address", (name,))
        for address, data, reference, key, pinned in values:
            if (_natural(address) > position or not isinstance(data, bytes)
                    or type(pinned) is not int or pinned not in (0, 1)):
                raise ValueError("invalid SQLite memory entry")
            if kind == "records" and isinstance(reference, str) and key is None and not pinned:
                edges += _check_record(db, name, address, data, reference)
                extra = reference.encode()
            elif kind == "pages" and reference is None and (key is None or isinstance(key, bytes)):
                extra = key or b""
            else:
                raise ValueError("entry does not match channel kind")
            size += len(data) + len(extra)
            rows += 1
            yield dict(channel=2 * number - 1, address=address, bytes=data)
            flags = pinned | (2 if key is not None else 0)
            yield dict(channel=2 * number, address=address, bytes=bytes([flags]) + extra)
        if (size, rows) != (used, entries):
            raise ValueError("channel accounting mismatch")
        count += rows
        charged += size
    if (count != db.execute("SELECT count(*) FROM entries").fetchone()[0]
            or edges != db.execute("SELECT count(*) FROM parents").fetchone()[0]
            or charged != db.execute("SELECT used FROM store_meta").fetchone()[0]):
        raise ValueError("store accounting or provenance index mismatch")


def _snapshot(db: sqlite3.Connection) -> tuple[int, bytes, int]:
    db.execute("PRAGMA trusted_schema=OFF")
    db.execute("BEGIN")
    tables = {name for name, in db.execute("SELECT name FROM sqlite_schema WHERE type='table'")
              if not name.startswith("sqlite_")}
    if tables != {"store_meta", "channels", "entries", "parents"}:
        raise ValueError("unexpected tables in SQLite store")
    if db.execute("PRAGMA integrity_check").fetchone() != ("ok",):
        raise ValueError("SQLite integrity check failed")
    (meta,) = db.execute("SELECT id, version, capacity, used, clock FROM store_meta")
    identity, version, capacity, used, clock = meta
    if identity != 1 or version != 4 or _natural(used) > _natural(capacity):
        raise ValueError("expected a version 4 store within capacity")
    channels = db.execute("SELECT count(*) FROM channels").fetchone()[0]
    prefix = _MAGIC + struct.pack("<QQQQ", capacity, used, _natural(clock), channels)
    digest = hashlib.sha256(prefix)
    total = 1
    for page in _pages(db):
        digest.update(struct.pack("<QQQ", page["channel"], page["address"], len(page["bytes"])))
        digest.update(page["bytes"])
        total += 1
    return clock, prefix + digest.digest(), total


def _verify(store: IndexedStore, receipt: PageReceipt, pages: list[PageChange]) -> None:
    ends = array("q", [0]) * len(pages)
    output = bytearray(sum(len(page["bytes"]) for page in pages))
    points: list[PageLookup] = [dict(channel=page["channel"], address=page["address"]) for page in pages]
    if store.read_into(points, ends, output) != receipt:
        raise StoreConflict("migration snapshot changed")
    start = 0
    for page, end in zip(pages, ends, strict=True):
        if end != start + len(page["bytes"]) or memoryview(output)[start:end] != page["bytes"]:
            raise StoreConflict("migration content mismatch")
        start = end


def _transfer(db: sqlite3.Connection, store: IndexedStore, receipt: PageReceipt,
              header: bytes, total: int, batch: int, *, resume: bool) -> PageReceipt:
    _verify(store, receipt, [dict(channel=0, address=0, bytes=header)])
    remaining = receipt["entries"] - 1
    if not 0 <= remaining < total or (not resume and remaining != total - 1):
        raise StoreConflict("invalid migration length")
    stream = _pages(db)
    while remaining:
        copied = list(islice(stream, min(batch, remaining)))
        _verify(store, receipt, copied)
        remaining -= len(copied)
    while pending := list(islice(stream, batch)):
        pending.sort(key=lambda page: (page["channel"], page["address"]))
        receipt = store.update(receipt, receipt["transaction"] + 1, pending)
        _verify(store, receipt, pending)
    if receipt["entries"] != total:
        raise StoreConflict("unexpected page count")
    return receipt


def import_sqlite(source: Path, destination: Path, *, workspace: Path,
                  batch_pages: int = 1024, directory_bytes: int = 64 << 20) -> PageReceipt:
    """Copy a consistent v4 snapshot. Supply a dedicated private workspace.

    Keep the source quiescent through cutover. Retry with the same paths.
    The workspace retains the resumable copy until the owner removes it.
    """
    if type(batch_pages) is not int or batch_pages <= 0:
        raise ValueError("batch_pages must be positive")
    path = workspace / "snapshot"
    source = source.resolve()
    reserved = {source.with_name(source.name + suffix) for suffix in ("", "-wal", "-shm", "-journal")}
    if (destination.is_symlink() or path.is_symlink() or path.resolve() == destination.resolve()
            or any(item.resolve() in reserved for item in (workspace, path, destination))):
        raise ValueError("migration paths must be separate from each other and SQLite files")
    with closing(sqlite3.connect(source.as_uri() + "?mode=ro", uri=True)) as db:
        clock, header, total = _snapshot(db)
        if 16 + 40 * total > directory_bytes:
            raise BufferError("insufficient migration directory budget")
        result = IndexedStore(destination, directory_bytes=directory_bytes)
        if destination.exists():
            receipt = result.inspect()
            if receipt["clock"] != clock:
                raise StoreConflict("destination clock mismatch")
            return _transfer(db, result, receipt, header, total, batch_pages, resume=False)
        workspace.mkdir(mode=0o700, exist_ok=True)
        info = workspace.stat()
        if workspace.is_symlink() or info.st_mode & 0o077 or info.st_uid != os.getuid():
            raise PermissionError("migration requires an owner-only workspace")
        stage = IndexedStore(path, directory_bytes=directory_bytes)
        if not path.exists():
            with TemporaryDirectory(dir=workspace) as temporary:
                seed = IndexedStore(Path(temporary) / "seed", directory_bytes=directory_bytes)
                initial = seed.create(secrets.randbits(63) or 1, 1,
                                      [dict(channel=0, address=0, bytes=header)], clock=clock)
                seed.compact_to(path, initial)
        receipt = stage.inspect()
        if receipt["clock"] != clock:
            raise StoreConflict("staged clock mismatch")
        receipt = _transfer(db, stage, receipt, header, total, batch_pages, resume=True)
        published = stage.compact_to(destination, receipt)
        return _transfer(db, result, published, header, total, batch_pages, resume=False)
