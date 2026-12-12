"""The one durable store: every channel's entries on disk, under a single byte limit (§43, §64.10).

A ``Store`` is a host-provisioned SQLite file. An entry has an address, its channel's name and a whole number,
and is held as the bytes its writer encoded. All channels are charged against one limit of logical bytes, in
one writer transaction, across independent handles. Nothing is removed on its own: a full store refuses.

Two kinds of channel lie in it. A working memory writes the entries of its channels at the steps of its clock
and reads them back by step, or by a key that the writer gave (``nca.memory.working``). ``Records`` is a channel
of typed records with provenance, addressed by their digests and by the order they were appended in, read and
written under effects the host names (§43.2). The host provisions and closes the store; this is not an OS
isolation boundary. Capacity counts logical encoded bytes, not database pages, indexes or resident memory.
"""
from __future__ import annotations

import hashlib
import sqlite3
from collections.abc import Mapping, Sequence
from pathlib import Path

from nca.effects import require_effect
from nca.memory.records import MemoryFull, MemoryRecord, _decode
from nca.objects import Ref

VERSION = 4


class Store:
    """A SQLite file of channels under one limit of logical bytes.

    Opening an existing store requires the same capacity; provision a dedicated database path. A store written
    by the record store before channels (its schema 2) is taken over on opening, its records becoming the
    channel named ``adopt`` at the positions they had. Schema 1 also needs a host-certified
    ``legacy_cursor`` covering all positions ever issued, including deleted ones.
    """

    def __init__(self, path: str | Path, *, capacity_bytes: int, adopt: str = "records",
                 legacy_cursor: int | None = None) -> None:
        if legacy_cursor is not None and (type(legacy_cursor) is not int or legacy_cursor < 0):
            raise ValueError("legacy_cursor must be a nonnegative integer")
        if isinstance(capacity_bytes, bool) or not isinstance(capacity_bytes, int) or capacity_bytes < 0:
            raise ValueError("capacity_bytes must be a nonnegative integer")
        self._path = Path(path).absolute()
        self._db = sqlite3.connect(path)
        try:
            mode = self._db.execute("PRAGMA journal_mode=WAL").fetchone()[0]
            if mode != "wal":
                raise ValueError("a durable store requires a file-backed WAL database")
            self._db.execute("PRAGMA synchronous=FULL")
            with self._db:
                self._db.execute("BEGIN IMMEDIATE")
                self._db.execute("CREATE TABLE IF NOT EXISTS store_meta (id INTEGER PRIMARY KEY CHECK(id=1), "
                                 "version INTEGER, capacity INTEGER, used INTEGER, clock INTEGER)")
                self._db.execute("CREATE TABLE IF NOT EXISTS channels (name TEXT PRIMARY KEY, "
                                 "position INTEGER NOT NULL, used INTEGER NOT NULL, "
                                 "entries INTEGER NOT NULL, kind TEXT) WITHOUT ROWID")
                self._db.execute("CREATE TABLE IF NOT EXISTS entries (channel TEXT NOT NULL, "
                                 "address INTEGER NOT NULL, encoded BLOB NOT NULL, ref TEXT, key BLOB, "
                                 "pinned INTEGER NOT NULL DEFAULT 0, PRIMARY KEY (channel, address)) WITHOUT ROWID")
                self._db.execute("CREATE UNIQUE INDEX IF NOT EXISTS entries_by_ref ON entries (channel, ref) "
                                 "WHERE ref IS NOT NULL")
                self._db.execute("CREATE INDEX IF NOT EXISTS entries_by_key ON entries (channel, key, address) "
                                 "WHERE key IS NOT NULL")
                indexed = self._db.execute("SELECT 1 FROM sqlite_master WHERE name='parents'").fetchone()
                self._db.execute("CREATE TABLE IF NOT EXISTS parents (channel TEXT NOT NULL, parent TEXT NOT NULL, "
                                 "child TEXT NOT NULL, PRIMARY KEY (channel, parent, child)) WITHOUT ROWID")
                if indexed is None:
                    self._index_parents()
                self._db.execute("INSERT OR IGNORE INTO store_meta VALUES (1, ?, ?, 0, 0)", (VERSION, capacity_bytes))
                if self._db.execute("SELECT version FROM store_meta").fetchone() == (3,):
                    self._upgrade_channels()
                self._adopt(adopt, legacy_cursor)
                version, capacity = self._db.execute("SELECT version, capacity FROM store_meta").fetchone()
                if capacity != capacity_bytes or version != VERSION:
                    raise ValueError("store schema version or capacity does not match")
        except Exception:
            self._db.close()
            raise

    def _index_parents(self) -> None:
        records = self._db.execute("SELECT channel, ref, encoded FROM entries WHERE ref IS NOT NULL")
        self._db.executemany("INSERT OR IGNORE INTO parents VALUES (?, ?, ?)",
                             ((channel, parent, ref) for channel, ref, encoded in records
                              for parent in _decode(encoded).parents))

    def _upgrade_channels(self) -> None:
        """Infer the kind of live schema 3 channels. Empty ones retain their cursor until claimed."""
        self._db.execute("ALTER TABLE channels ADD COLUMN kind TEXT")
        for channel, pages, records in self._db.execute(
                "SELECT channel, COUNT(*) - COUNT(ref), COUNT(ref) FROM entries GROUP BY channel"):
            if pages and records:
                raise ValueError("cannot migrate a channel mixing records and pages")
            self._claim(channel, "records" if records else "pages")
        self._db.execute("UPDATE store_meta SET version=?", (VERSION,))

    def _claim(self, channel: str, kind: str) -> None:
        """Bind a name permanently within the caller's write transaction."""
        self._db.execute("INSERT INTO channels VALUES (?, 0, 0, 0, ?) ON CONFLICT(name) DO UPDATE "
                         "SET kind=excluded.kind WHERE kind IS NULL", (channel, kind))
        if self._db.execute("SELECT kind FROM channels WHERE name=?", (channel,)).fetchone() != (kind,):
            raise ValueError("channel already bound to another kind of data")

    def _adopt(self, channel: str, legacy_cursor: int | None) -> None:
        """Take over the records of a store from before channels."""
        if self._db.execute("SELECT 1 FROM sqlite_master WHERE name='memory_meta'").fetchone() is None:
            return
        version, capacity, used, count = self._db.execute(
            "SELECT version, capacity, used, records FROM memory_meta WHERE id=1").fetchone()
        if version == 1:
            position = legacy_cursor
        elif version == 2:
            position = self._db.execute("SELECT position FROM memory_meta WHERE id=1").fetchone()[0]
        else:
            raise ValueError("unknown memory schema version")
        largest = self._db.execute("SELECT COALESCE(MAX(position), 0) FROM memory_records").fetchone()[0]
        if position is None or position < largest:
            raise ValueError(f"schema {version} needs legacy_cursor covering all issued positions")
        rows = self._db.execute("SELECT ref, encoded, position FROM memory_records").fetchall()
        self._db.executemany("INSERT INTO entries (channel, address, encoded, ref) VALUES (?, ?, ?, ?)",
                             [(channel, at, encoded, ref) for ref, encoded, at in rows])
        self._index_parents()
        self._db.execute("INSERT INTO channels VALUES (?, ?, ?, ?, 'records')", (channel, position, used, count))
        self._db.execute("UPDATE store_meta SET capacity=?, used=used+?", (capacity, used))
        for table in ("memory_records", "memory_parents", "memory_meta"):
            self._db.execute(f"DROP TABLE IF EXISTS {table}")

    def _journal_path(self) -> Path:
        # Accessing the connection also checks its thread and open state.
        if self._db.in_transaction:
            raise sqlite3.ProgrammingError("cannot start a page journal inside a store transaction")
        return self._path

    def close(self) -> None:
        """Host lifecycle operation; close after outstanding calls finish."""
        self._db.close()

    def usage(self) -> tuple[int, int]:
        """Charged logical bytes of all channels, and the limit."""
        used, capacity = self._db.execute("SELECT used, capacity FROM store_meta").fetchone()
        return used, capacity

    def records(self, *, read_effect: str, write_effect: str, channel: str = "records") -> Records:
        """A channel of typed records, read and appended under the effects named."""
        return Records(self, channel, read_effect, write_effect)

    def clock(self) -> int:
        """The step the working memory that writes here had come to when it last wrote."""
        return self._db.execute("SELECT clock FROM store_meta").fetchone()[0]

    def write(self, rows: Sequence[tuple[str, int, bytes, bytes | None]], clock: int, *,
              expire: Mapping[str, int] | None = None) -> None:
        """Expire old pages, admit writes and advance the clock in one transaction."""
        cutoffs = expire or {}
        with self._db:
            self._db.execute("BEGIN IMMEDIATE")
            if clock < self.clock():
                raise ValueError("cannot rewind the store clock")
            for channel, before in cutoffs.items():
                self._forget(channel, before)
            totals: dict[str, tuple[int, int, int]] = {}
            live = []
            for channel, address, encoded, key in rows:
                if channel not in totals:
                    self._claim(channel, "pages")
                    totals[channel] = (0, 0, address)
                if address < cutoffs.get(channel, address):
                    continue
                used, count, high = totals[channel]
                totals[channel] = used + len(encoded) + len(key or b""), count + 1, max(address, high)
                live.append((channel, address, encoded, key))
            self._charge(sum(used for used, _, _ in totals.values()))
            self._db.executemany("INSERT INTO entries (channel, address, encoded, key) VALUES (?, ?, ?, ?)", live)
            for channel, total in totals.items():
                self._count(channel, *total)
            self._db.execute("UPDATE store_meta SET clock=?", (clock,))

    def _charge(self, charge: int) -> None:
        used, capacity = self._db.execute("SELECT used, capacity FROM store_meta").fetchone()
        if charge > capacity - used:
            raise MemoryFull("the store's logical-byte capacity is exhausted")
        self._db.execute("UPDATE store_meta SET used=used+?", (charge,))

    def _count(self, channel: str, used: int, entries: int, position: int = 0) -> None:
        self._db.execute("INSERT INTO channels (name, position, used, entries) VALUES (?, ?, ?, ?) ON CONFLICT(name) DO UPDATE SET "
                         "position=MAX(position, excluded.position), used=used+excluded.used, "
                         "entries=entries+excluded.entries", (channel, position, used, entries))

    def read(self, channel: str, first: int, last: int | None = None) -> list[tuple[int, bytes]]:
        """The entries of a channel from one address to another, both included, oldest first; one where ``last``
        is ``None``."""
        return self._db.execute("SELECT address, encoded FROM entries WHERE channel=? AND ref IS NULL AND address BETWEEN ? AND ? "
                                "ORDER BY address", (channel, first, first if last is None else last)).fetchall()

    def read_some(self, channel: str, addresses: Sequence[int]) -> list[tuple[int, bytes]]:
        """The entries of a channel at the addresses given, where there are any, oldest first."""
        found: list[tuple[int, bytes]] = []
        for start in range(0, len(addresses), 500):
            some = addresses[start:start + 500]
            found += self._db.execute("SELECT address, encoded FROM entries WHERE channel=? AND ref IS NULL AND address IN "
                                      f"({','.join('?' * len(some))})", (channel, *some)).fetchall()
        return sorted(found)

    def newest(self, channel: str, key: bytes) -> int | None:
        """The address of the newest entry of a channel that was written under a key."""
        row = self._db.execute("SELECT MAX(address) FROM entries WHERE channel=? AND ref IS NULL AND key=?", (channel, key)).fetchone()
        return row[0]

    def pinned(self, channel: str, address: int) -> bool:
        """Whether a page survives its ordinary retention window."""
        return self._db.execute("SELECT 1 FROM entries WHERE channel=? AND address=? AND pinned=1 "
                                "AND ref IS NULL", (channel, address)).fetchone() is not None

    def pin(self, channel: str, address: int, pinned: bool, *, before: int | None = None) -> None:
        """Change a page pin and reclaim released expired pages atomically."""
        with self._db:
            self._db.execute("UPDATE entries SET pinned=? WHERE channel=? AND address=? AND ref IS NULL",
                             (int(pinned), channel, address))
            if before is not None:
                self._forget(channel, before)

    def forget(self, channel: str, before: int) -> None:
        """Delete only unpinned pages below an address and free their charge."""
        with self._db:
            self._db.execute("BEGIN IMMEDIATE")
            self._forget(channel, before)

    def _forget(self, channel: str, before: int) -> None:
        where = "channel=? AND address<? AND pinned=0 AND ref IS NULL"
        used, count = self._db.execute("SELECT COALESCE(SUM(LENGTH(encoded) + COALESCE(LENGTH(key), 0)), 0), "
                                       f"COUNT(*) FROM entries WHERE {where}", (channel, before)).fetchone()
        if count:
            self._db.execute(f"DELETE FROM entries WHERE {where}", (channel, before))
            self._count(channel, -used, -count)
            self._db.execute("UPDATE store_meta SET used=used-?", (used,))


class Records:
    """A channel of immutable typed records in a store (§43).

    Reads and appends require the configured effects, which are host policy and not saved, so reopening cannot
    silently grant an expert authority. Independent handles serialize append and remove transactions. Records
    are never updated; ``remove`` deletes one record and frees its charge, refusing records other records name
    as parents, and choosing what to remove is an eviction policy's job (§43.11). Duplicate appends are
    idempotent. The channel keeps an append high-water mark even after every record is removed (§43.12).
    """

    def __init__(self, store: Store, channel: str, read_effect: str, write_effect: str) -> None:
        if not read_effect or not write_effect:
            raise ValueError("memory effect identifiers must be nonempty")
        self.store, self.channel, self.read_effect, self.write_effect = store, channel, read_effect, write_effect
        self._db = store._db
        with self._db:
            self._db.execute("BEGIN IMMEDIATE")
            store._claim(channel, "records")

    def close(self) -> None:
        """Close the store this channel lies in."""
        self.store.close()

    def usage(self) -> tuple[int, int]:
        """Charged logical bytes and record count of this channel, from one snapshot."""
        require_effect(self.read_effect)
        row = self._db.execute("SELECT used, entries FROM channels WHERE name=?", (self.channel,)).fetchone()
        return (0, 0) if row is None else row

    def scan(self, *, after: int = 0, limit: int) -> tuple[tuple[int, Ref], ...]:
        """Bounded append-order references for external index rebuilding.

        Continue after the last returned position. Concurrent appends get higher positions, so advancing a
        cursor cannot skip a later committed append. This is enumeration, not a semantic recall strategy.
        """
        require_effect(self.read_effect)
        if any(isinstance(value, bool) or not isinstance(value, int) or value < 0 for value in (after, limit)):
            raise ValueError("scan cursor and limit must be nonnegative integers")
        return tuple(self._db.execute("SELECT address, ref FROM entries WHERE channel=? AND address>? "
                                      "ORDER BY address LIMIT ?", (self.channel, after, limit)).fetchall())

    def _encoded(self, reference: Ref) -> tuple[bytes, int] | None:
        return self._db.execute("SELECT encoded, address FROM entries WHERE channel=? AND ref=?",
                                (self.channel, reference)).fetchone()

    def get(self, reference: Ref) -> MemoryRecord:
        """The exact immutable record bound to a verified reference; ``KeyError`` where there is none."""
        require_effect(self.read_effect)
        row = self._encoded(reference)
        if row is None:
            raise KeyError(reference)
        if _digest(row[0]) != reference:
            raise ValueError("memory record digest mismatch")
        return _decode(row[0])

    def append(self, record: MemoryRecord) -> Ref:
        return self.append_position(record)[1]

    def append_position(self, record: MemoryRecord) -> tuple[int, Ref]:
        """Atomically admit a record and return its durable append position.

        Duplicate records retain their original positions. Callers needing a fresh ticket must include a fresh
        nonce in their record's contents.
        """
        require_effect(self.write_effect)
        encoded = record.encode()
        reference = _digest(encoded)
        charge = len(encoded) + len(reference.encode())
        with self._db:
            self._db.execute("BEGIN IMMEDIATE")
            existing = self._encoded(reference)
            if existing is not None:
                if existing[0] != encoded:
                    raise ValueError("memory identity collision or corruption")
                return existing[1], reference
            self.store._charge(charge)
            for parent in record.parents:
                row = self._encoded(parent)
                if row is None:
                    raise ValueError("memory parent does not exist")
                if parent == record.supersedes:
                    if _digest(row[0]) != parent:
                        raise ValueError("superseded memory digest mismatch")
                    if _decode(row[0]).type_id != record.type_id:
                        raise ValueError("superseded record has a different type")
            high = self._db.execute("SELECT position FROM channels WHERE name=?", (self.channel,)).fetchone()
            position = (0 if high is None else high[0]) + 1
            self._db.execute("INSERT INTO entries (channel, address, encoded, ref) VALUES (?, ?, ?, ?)",
                             (self.channel, position, encoded, reference))
            self._db.executemany("INSERT INTO parents VALUES (?, ?, ?)",
                                 [(self.channel, parent, reference) for parent in dict.fromkeys(record.parents)])
            self.store._count(self.channel, charge, 1, position)
        return position, reference

    def remove(self, reference: Ref) -> int:
        """Delete one record and free its logical charge, which is returned.

        Missing references raise ``KeyError``; a record still named as a parent by another record is refused,
        so provenance never dangles.
        """
        require_effect(self.write_effect)
        with self._db:
            self._db.execute("BEGIN IMMEDIATE")
            row = self._encoded(reference)
            if row is None:
                raise KeyError(reference)
            if self._db.execute("SELECT 1 FROM parents WHERE channel=? AND parent=? LIMIT 1",
                                (self.channel, reference)).fetchone() is not None:
                raise ValueError("memory record is a parent of a retained record")
            charge = len(row[0]) + len(reference.encode())
            self._db.execute("DELETE FROM entries WHERE channel=? AND ref=?", (self.channel, reference))
            self._db.execute("DELETE FROM parents WHERE channel=? AND child=?", (self.channel, reference))
            self.store._count(self.channel, -charge, -1)
            self._db.execute("UPDATE store_meta SET used=used-?", (charge,))
        return charge


def _digest(encoded: bytes) -> Ref:
    return "sha256:" + hashlib.sha256(encoded).hexdigest()
