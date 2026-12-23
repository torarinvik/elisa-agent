"""Stores that the earlier Python code wrote, in each version of its format, against what that code read from them.

``old_stores`` holds a store of version 1 from before and after records could be removed, and one of each later version.
Beside each lies what its own code read. Version 3 was never released: it is version 4 without the kinds of its channels.
"""

import json
import shutil
import sqlite3
from pathlib import Path
from typing import Any

import pytest

from sqlite_store import SqliteStore

from nca import native
from nca.effects import expert_scope
from nca.memory import IndexedStore, MemoryFull, MemoryRecord, Store, StoreConflict
from nca.memory.legacy import import_sqlite

pytestmark = pytest.mark.skipif(native.load("old_stores") is None,
                                reason="needs the kernel for old stores: python -m nca.native old_stores")

FILES = Path(__file__).parent / "old_stores"
#: What a version 1 file does not say. The second of them gave out 6 positions, the last to a record that is gone.
CURSORS = {"first": 4, "first_removing": 6}
FOLLOWING = {"first": 5, "first_removing": 7}
NAMES = ("first", "first_removing", "second", "third", "fourth")
SCOPE = frozenset({"read", "write"})


@pytest.fixture(params=NAMES)
def old(request: pytest.FixtureRequest, tmp_path: Path) -> tuple[str, Path]:
    return request.param, Path(shutil.copy(FILES / f"{request.param}.sqlite", tmp_path / "old store"))


def told(name: str) -> dict[str, Any]:
    found: dict[str, Any] = json.loads((FILES / f"{name}.json").read_text())
    return found


def check(store: IndexedStore, expected: dict[str, Any], names: dict[str, str]) -> None:
    for name, channel in expected["channels"].items():
        read = store.read_channel(names.get(name, name))
        assert read["capacity"] == expected["capacity"]
        assert store.inspect()["clock"] == expected["clock"]
        if "pages" in channel:
            assert read["used"] == expected["used"]
            assert [[row["address"], row["bytes"].hex(), row["pinned"]] for row in read["rows"]] == channel["pages"]
            continue
        records = store.records(channel=names.get(name, name), read_effect="read", write_effect="write")
        with expert_scope(SCOPE):
            assert list(records.usage()) == channel["usage"]
            assert [[at, ref, records.get(ref).encode().hex()] for at, ref in records.scan(limit=100)] == channel["records"]
    for name, key, address in expected.get("newest", ()):
        rows = store.read_channel(name, key=bytes.fromhex(key))["rows"]
        assert [row["address"] for row in rows] == ([] if address is None else [address])


@pytest.mark.parametrize("channel", ["records", "my 'own' λ"])
def test_every_version_is_imported_as_its_own_code_read_it(old: tuple[str, Path], tmp_path: Path, channel: str) -> None:
    name, source = old
    before = source.read_bytes()
    receipt = import_sqlite(source, tmp_path / "new", channel=channel, legacy_cursor=CURSORS.get(name))
    store = IndexedStore(tmp_path / "new")
    check(store, told(name), {"records": channel})
    assert source.read_bytes() == before
    assert sorted(path.name for path in tmp_path.iterdir()) == ["new", "old store"]
    # The same file again changes nothing, also after the store went on.
    image = (tmp_path / "new").read_bytes()
    assert import_sqlite(source, tmp_path / "new", channel=channel, legacy_cursor=CURSORS.get(name)) == receipt
    assert (tmp_path / "new").read_bytes() == image
    records = store.records(channel=channel if "records" in told(name)["channels"] else "notes", read_effect="read",
                            write_effect="write")
    with expert_scope(SCOPE):
        assert records.append_position(MemoryRecord("item", b"new", "source", 8.0))[0] == FOLLOWING.get(name, 8)
    image = (tmp_path / "new").read_bytes()
    again = import_sqlite(source, tmp_path / "new", channel=channel, legacy_cursor=CURSORS.get(name))
    assert again["store"] == receipt["store"] and again["generation"] == receipt["generation"] + 1
    assert (tmp_path / "new").read_bytes() == image


def test_import_agrees_with_the_old_store_that_upgraded_the_file(old: tuple[str, Path], tmp_path: Path) -> None:
    name, source = old
    import_sqlite(source, tmp_path / "new", legacy_cursor=CURSORS.get(name))
    store = IndexedStore(tmp_path / "new")
    reference = SqliteStore(source, capacity_bytes=5000, legacy_cursor=CURSORS.get(name))
    try:
        for channel, position, kind in reference._db.execute("SELECT name, position, kind FROM channels").fetchall():
            rows = store.read_channel(channel)["rows"]
            assert [(row["address"], row["bytes"]) for row in rows] == reference._db.execute(
                "SELECT address, encoded FROM entries WHERE channel=? AND ref IS NULL ORDER BY address", (channel,)).fetchall()
            assert store.read_channel(channel)["used"] == reference.usage()[0]
            if kind == "records":
                ours, theirs = (one.records(channel=channel, read_effect="read", write_effect="write")
                                for one in (store, reference))
                with expert_scope(SCOPE):
                    for at, ref in theirs.scan(limit=100):
                        assert ours.get(ref) == theirs.get(ref)
                    record = MemoryRecord("item", b"next", "source", 9.0)
                    assert ours.append_position(record) == theirs.append_position(record) == (position + 1, record.ref)
    finally:
        reference.close()


@pytest.mark.parametrize("name", ["third", "fourth"])
def test_a_store_without_its_list_of_parents(name: str, tmp_path: Path) -> None:
    source = Path(shutil.copy(FILES / f"{name}.sqlite", tmp_path / "old"))
    with sqlite3.connect(source) as db:
        db.execute("DROP TABLE parents")
    db.close()
    import_sqlite(source, tmp_path / "new")
    check(IndexedStore(tmp_path / "new"), told(name), {})


@pytest.mark.parametrize("cursor", [None, 0, 4])
def test_the_first_version_needs_the_positions_it_gave_out(tmp_path: Path, cursor: int | None) -> None:
    with pytest.raises(ValueError, match="legacy_cursor"):
        import_sqlite(FILES / "first_removing.sqlite", tmp_path / "new", legacy_cursor=cursor)
    assert not list(tmp_path.iterdir())


@pytest.mark.parametrize(("name", "damage"), [
    ("first", "UPDATE memory_meta SET version=3"),
    ("first", "UPDATE memory_meta SET records=9"),
    ("second", "UPDATE memory_meta SET used=used+1"),
    ("second", "UPDATE memory_meta SET position=2"),
    ("second", "UPDATE memory_records SET encoded=x'7b7d' WHERE position=2"),
    ("second", "DELETE FROM memory_records WHERE position=1"),
    ("second", "UPDATE memory_records SET position=9 WHERE position=1"),
    ("second", "CREATE TABLE another (value)"),
    ("third", "UPDATE store_meta SET version=2"),
    ("third", "UPDATE entries SET ref='ref' WHERE channel='other'"),
    ("third", "INSERT INTO entries VALUES ('notes', 90, x'', NULL, NULL, 0)"),
    ("third", "DELETE FROM channels WHERE name='other'"),
])
def test_damage_fails_the_import_as_a_whole(tmp_path: Path, name: str, damage: str) -> None:
    source = Path(shutil.copy(FILES / f"{name}.sqlite", tmp_path / "old"))
    with sqlite3.connect(source) as db:
        db.execute(damage)
    db.close()
    before = source.read_bytes()
    with pytest.raises(ValueError):
        import_sqlite(source, tmp_path / "new", legacy_cursor=CURSORS.get(name))
    assert source.read_bytes() == before and [path.name for path in tmp_path.iterdir()] == ["old"]


def test_another_file_at_the_destination_stays(old: tuple[str, Path], tmp_path: Path) -> None:
    name, source = old
    import_sqlite(FILES / ("second.sqlite" if name != "second" else "fourth.sqlite"), tmp_path / "new")
    before = (tmp_path / "new").read_bytes()
    with pytest.raises(StoreConflict):
        import_sqlite(source, tmp_path / "new", legacy_cursor=CURSORS.get(name))
    assert (tmp_path / "new").read_bytes() == before


def test_a_full_store_stays_full(tmp_path: Path) -> None:
    import_sqlite(FILES / "second.sqlite", tmp_path / "new")
    store = Store(tmp_path / "new", capacity_bytes=5000)
    with expert_scope(SCOPE), pytest.raises(MemoryFull):
        store.records(read_effect="read", write_effect="write").append(MemoryRecord("item", bytes(2000), "source", 1.0))


def test_opening_an_old_file_names_the_import(old: tuple[str, Path]) -> None:
    _, source = old
    before = source.read_bytes()
    for opened in (lambda: Store(source, capacity_bytes=5000), lambda: IndexedStore(source).inspect(),
                   lambda: IndexedStore(source).read_channel("records"),
                   lambda: IndexedStore(source).records(read_effect="read", write_effect="write")):
        with pytest.raises(ValueError, match="import_sqlite"):
            opened()
    # Also one that is too short for a store.
    short = source.with_name("short")
    short.write_bytes(before[:512])
    with pytest.raises(ValueError, match="import_sqlite"):
        Store(short, capacity_bytes=5000)
    assert source.read_bytes() == before
