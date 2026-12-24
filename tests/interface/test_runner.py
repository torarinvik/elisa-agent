"""Exercise the standalone runner across process boundaries with versioned records."""

import hashlib
import os
import struct
import subprocess
from array import array
from pathlib import Path

import pytest

from sqlite_store import SqliteStore
from storage_format import checksum, descriptor

from nca import native
from nca.memory import IndexedStore, PageChange, PageLookup, StoreConflict
from nca.memory.legacy import import_sqlite_runner


def text(value: bytes) -> bytes:
    return struct.pack("<I", len(value)) + value


def integers(*values: int) -> bytes:
    return struct.pack(f"<I{len(values)}q", len(values), *values)


def numbers(*values: float) -> bytes:
    return struct.pack(f"<I{len(values)}d", len(values), *values)


def header(tag: bytes, version: int = 1) -> bytes:
    return tag + struct.pack("<I", version)


def snapshot(path: Path, generation: int) -> dict[tuple[int, int], bytes]:
    image = path.read_bytes()
    position = (generation % 2) * 4096
    offset, length = struct.unpack_from("<QQ", image, position + 32)
    directory = image[offset:offset + length]
    assert image[position:position + 64] == descriptor(generation, offset, directory)
    assert directory[:16] == struct.pack("<8sQ", b"NCAPAGE\x01", generation)
    pages = {}
    for channel, address, start, size, digest in struct.iter_unpack("<5Q", directory[16:]):
        assert 8192 <= start <= start + size <= offset
        data = image[start:start + size]
        assert checksum(data) == digest
        assert (channel, address) not in pages
        pages[channel, address] = data
    assert list(pages) == sorted(pages)
    return pages


def interrupted_runner(compiler: str, folder: Path) -> Path:
    """Lose both publication acknowledgements and fail the second reconciliation."""
    source = native.ABI.parent
    storage = folder / "storage"
    storage.mkdir()
    for part in (source / "storage").glob("*.elisa.inc"):
        (storage / part.name).write_bytes(part.read_bytes())
    publication = storage / "publication.elisa.inc"
    code = publication.read_text()
    installed = "try StorePublication::install(stream, root)"
    resync = "raise RootError.Uncertain if not PosixFile::synchronize(stream)"
    assert code.count(installed) == code.count(resync) == 1
    code = code.replace(installed, installed + "\n            raise RootError.Uncertain if root.generation > 0")
    code = code.replace(resync, "raise RootError.Storage if current.generation == 2\n                            " + resync)
    publication.write_text(code)
    entry = folder / "interrupted.elisa"
    runner = source / "runner"
    entry.write_text((runner / "runner.elisa").read_text().replace(
        'include "./', f'include "{runner}/').replace('include "../storage/', 'include "./storage/'))
    binary = folder / "interrupted"
    subprocess.run([compiler, *native.compile_flags(), "-l", "dl", "-emit", "exe", "-o", binary,
                    entry], check=True, timeout=25)
    return binary


def test_restart_and_failed_batch(tmp_path: Path) -> None:
    compiler, runtime = os.getenv("ELISA_STAGE1"), os.getenv("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ for standalone integration")
    here = Path(__file__).parent
    folder = tmp_path / "libraries"
    folder.mkdir()
    describer = tmp_path / "describer.so"
    native.build_expert(Path(compiler), here / "described.elisa", Path(runtime), folder / "first.so")
    native.build_expert(Path(compiler), here.parent / "native/describer.elisa", Path(runtime), describer)
    indexed = tmp_path / "indexed"
    runner = tmp_path / "runner"
    reference = tmp_path / "reference"
    provision = tmp_path / "provision"
    subprocess.run([compiler, *native.compile_flags(), "-emit", "exe", "-o", provision,
                    here / "provision.elisa"], check=True, timeout=25)
    subprocess.run([compiler, *native.compile_flags(), "-l", "dl", "-emit", "exe", "-o", runner,
                    native.ABI.parent / "runner/runner.elisa"], check=True, timeout=25)
    subprocess.run([compiler, *native.compile_flags(), "-l", "sqlite3", "-l", "dl", "-emit", "exe",
                    "-o", reference, here / "sqlite_runner.elisa"], check=True, timeout=25)
    def prefix(*kinds: int) -> bytes:
        return b"".join((
            header(b"NCAR"), text(os.fsencode(folder)), text(os.fsencode(describer)),
            struct.pack("<qd", 1, 1.), integers(*kinds), struct.pack("<dI", 1., 1),
            text(b"example.first"), text(b"1.0"), struct.pack("<qq", 0, -1), numbers(), numbers(1.),
        ))

    configuration_prefix = prefix()
    configuration_suffix = b"".join((
        text(b"example.value"), text(b"example.byte"),
        integers(2, -1, 1, -1, -1), struct.pack("<d", 0.),
    ))
    configuration = configuration_prefix + struct.pack("<I", 0) + configuration_suffix
    path = tmp_path / "store.db"
    store = SqliteStore(path, capacity_bytes=65536)
    try:
        rows = [("configuration", 0, configuration, None)]
        for index, payload in enumerate((b"A", b"B")):
            batch = header(b"NCAB") + text(payload) + integers(1) + numbers(float(index))
            rows.append(("batches", index, batch, None))
        store.write(rows, 0)
        inputs = [tmp_path / f"input-{i}" for i in range(len(rows))]
        for target, row in zip(inputs, rows, strict=True):
            target.write_bytes(row[2])
        subprocess.run([provision, indexed, *inputs], check=True, timeout=5)
        # Decode both exploration entries and reject overlapping group claims.
        terms = numbers(0., 1., 0., 1., 0., 1., 1.)
        for group, expected_status in ((2, 0), (1, 4)):
            configured = tmp_path / f"configured-{group}"
            source = tmp_path / f"configuration-{group}"
            entries = struct.pack("<I", 2) + integers(1) + terms + integers(group) + terms
            source.write_bytes(configuration_prefix + entries + configuration_suffix)
            subprocess.run([provision, configured, source, *inputs[1:]], check=True, timeout=5)
            before_configuration = configured.read_bytes()
            assert subprocess.run([runner, configured, "0"], timeout=5).returncode == expected_status
            assert configured.read_bytes() == before_configuration
        # A signal read as how seldom an expert was asked is decoded; a kind no signal has is refused.
        for kind, expected_status in ((1, 0), (3, 4)):
            configured = tmp_path / f"signal-{kind}"
            source = tmp_path / f"signal-configuration-{kind}"
            source.write_bytes(prefix(kind) + struct.pack("<I", 0) + configuration_suffix)
            subprocess.run([provision, configured, source, *inputs[1:]], check=True, timeout=5)
            assert subprocess.run([runner, configured, "0"], timeout=5).returncode == expected_status
        initial = snapshot(indexed, 0)
        assert initial == {(1, 0): configuration, (2, 0): rows[1][2], (2, 1): rows[2][2],
                           (2, 2): rows[2][2][:2]}
        with_host = native.load("indexed_pages") is not None
        importing = with_host and native.load("old_stores") is not None
        if with_host:
            hosted = tmp_path / "hosted"
            host = IndexedStore(hosted)
            changes: list[PageChange] = [dict(channel=channel, address=address, bytes=value)
                                         for (channel, address), value in initial.items()]
            creation = host.create(42, 10, changes)
            assert hosted.read_bytes() == indexed.read_bytes()
            subprocess.run([runner, hosted, "1"], check=True, timeout=5)
            with pytest.raises(StoreConflict):
                host.update(creation, 12, [])
            checkpoint = host.inspect()
            assert checkpoint["generation"] == checkpoint["clock"] == 1
            saved = snapshot(hosted, 1)[4, 1]
            # Version one had no identity between the clock and learned arrays.
            legacy = header(b"NCAS") + saved[8:16] + saved[52:]
            for label, channel, address, data, status in (
                ("legacy", 4, 1, legacy, 3),
                ("policy", 1, 0, configuration[:-8] + struct.pack("<d", 0.5), 7),
                ("version", 1, 0, configuration.replace(text(b"1.0"), text(b"2.0")), 7),
            ):
                changed = tmp_path / label
                changed.write_bytes(hosted.read_bytes())
                IndexedStore(changed).update(checkpoint, 12, [
                    dict(channel=channel, address=address, bytes=data),
                ])
                unchanged = changed.read_bytes()
                assert subprocess.run([runner, changed, "1"], timeout=5).returncode == status
                assert changed.read_bytes() == unchanged
            upgrade = tmp_path / "upgrade"
            subprocess.run([compiler, *native.compile_flags(), "-l", "dl", "-emit", "exe", "-o", upgrade,
                            native.ABI.parent / "runner/upgrade.elisa"], check=True, timeout=25)
            original = tmp_path / "legacy"
            staging = tmp_path / "staging"
            upgraded = tmp_path / "upgraded"
            legacy_image = original.read_bytes()
            command = [upgrade, original, staging, upgraded]
            staging.write_bytes(b"occupied")
            assert subprocess.run(command, timeout=5).returncode == 2
            assert staging.read_bytes() == b"occupied" and not upgraded.exists()
            staging.unlink()
            subprocess.run(command, check=True, timeout=5)
            assert not staging.exists()
            upgraded_image = upgraded.read_bytes()
            assert subprocess.run(command, timeout=5).returncode == 2
            assert upgraded.read_bytes() == upgraded_image and not staging.exists()
            assert original.read_bytes() == legacy_image
            migrated = IndexedStore(upgraded)
            assert migrated.inspect() == dict(checkpoint, generation=3, transaction=13)
            restored = bytearray(len(saved))
            migrated.read_into([dict(channel=4, address=1)], array("q", [0]), restored)
            assert restored == saved
            subprocess.run([runner, upgraded, "1"], check=True, timeout=5)
            assert migrated.inspect()["clock"] == 2
            relocated = tmp_path / "relocated"
            assert host.compact_to(relocated, checkpoint) == checkpoint
            subprocess.run([runner, relocated, "1"], check=True, timeout=5)
            assert host.inspect() == checkpoint
            # Replace the malformed third batch from Python after native execution.
            host.update(checkpoint, 12, [dict(channel=2, address=2, bytes=rows[1][2])])
            subprocess.run([runner, hosted], check=True, timeout=5)
            ends = array("q", [0] * 4)
            packed = bytearray(4096)
            points: list[PageLookup] = [dict(channel=3, address=i) for i in range(3)]
            points.append(dict(channel=4, address=3))
            receipt = host.read_into(points, ends, packed)
            assert receipt["clock"] == 3 and receipt["generation"] == 4
            assert packed[ends[2]:ends[2] + 16] == header(b"NCAS", 2) + struct.pack("<q", 3)
        continuous = tmp_path / "continuous"
        continuous.write_bytes(indexed.read_bytes())
        subprocess.run([runner, continuous, "2"], check=True, timeout=5)
        interrupted = tmp_path / "lost-ack"
        interrupted.write_bytes(indexed.read_bytes())
        faulting = interrupted_runner(compiler, tmp_path)
        subprocess.run([faulting, interrupted, "1"], check=True, timeout=5)
        assert snapshot(interrupted, 1) == snapshot(continuous, 1)
        assert subprocess.run([faulting, interrupted, "1"], timeout=5).returncode == 9
        assert interrupted.read_bytes() == continuous.read_bytes()
        # Restart must reach the malformed third input without replaying feedback.
        assert subprocess.run([runner, interrupted, "1"], timeout=5).returncode == 3
        assert interrupted.read_bytes() == continuous.read_bytes()
        results = {}
        for done, expected in enumerate((b"A", b"B"), 1):
            subprocess.run([runner, indexed, "1"], check=True, timeout=5)
            subprocess.run([reference, path, "1"], check=True, timeout=5)
            assert store.clock() == done
            result = header(b"NCAO") + struct.pack("<qqq", 2, 1, 1) + integers(0) + integers(1) + text(expected)
            assert store.read("results", done - 1, done - 1) == [(done - 1, result)]
            state = store.read("learned", 0, done)
            assert len(state) == 1 and state[0][0] == done
            assert state[0][1].startswith(header(b"NCAS", 2) + struct.pack("<q", done)
                                           + text(hashlib.sha256(configuration).digest())
                                           + integers(done) + numbers(float(done - 1)))
            if importing and done == 1:
                imported = tmp_path / "imported"
                workspace = tmp_path / "import-work"
                whole = import_sqlite_runner(path, tmp_path / "whole", workspace=tmp_path / "whole-work", upgrade=upgrade)
                # An attempt that ended after its first page.
                workspace.mkdir(mode=0o700)
                stage = IndexedStore(workspace / "runner")
                stage.update(stage.create(whole["store"], 1, [], clock=whole["clock"]), 2,
                             [dict(channel=1, address=0, bytes=configuration)])
                assert stage.inspect()["entries"] == 1
                receipt = import_sqlite_runner(path, imported, workspace=workspace, upgrade=upgrade, batch_pages=2)
                assert receipt["store"] == whole["store"] and receipt["entries"] == whole["entries"]
                assert receipt == import_sqlite_runner(path, imported, workspace=workspace, upgrade=upgrade)
                subprocess.run([runner, imported, "1"], check=True, timeout=5)
                old_db = tmp_path / "version-one.db"
                old = SqliteStore(old_db, capacity_bytes=65536)
                try:
                    old.write([*rows, ("results", 0, result, None), ("learned", 1, legacy, None)], 1)
                finally:
                    old.close()
                original_bytes = old_db.read_bytes()
                converted = tmp_path / "converted"
                with pytest.raises(ValueError, match="confirm"):
                    import_sqlite_runner(old_db, converted, workspace=workspace, upgrade=upgrade)
                assert not converted.exists()
                import_sqlite_runner(old_db, converted, workspace=tmp_path / "old-work", upgrade=upgrade,
                                     trust_legacy_configuration=True)
                assert old_db.read_bytes() == original_bytes
                subprocess.run([runner, converted, "1"], check=True, timeout=5)
            if importing and done == 2:
                for migrated_path in (imported, converted):
                    output = bytearray(len(result) + len(state[0][1]))
                    migrated_points: list[PageLookup] = [dict(channel=3, address=1), dict(channel=4, address=2)]
                    observed = IndexedStore(migrated_path).read_into(migrated_points, array("q", [0, 0]), output)
                    assert observed["clock"] == 2 and output == result + state[0][1]
            if with_host:
                assert packed[ends[done - 2] if done > 1 else 0:ends[done - 1]] == result
            results[3, done - 1] = result
            assert snapshot(indexed, done) == initial | results | {(4, done): state[0][1]}
        if with_host:
            assert snapshot(relocated, 2) == snapshot(indexed, 2)
        before = indexed.read_bytes()
        assert continuous.read_bytes() == before
        # A torn publication leaves the preceding generation valid. The same
        # input must produce the same result when the last batch is replayed.
        damaged = tmp_path / "damaged"
        damaged.write_bytes(bytes(64) + before[64:])
        subprocess.run([runner, damaged, "1"], check=True, timeout=5)
        assert snapshot(damaged, 2) == snapshot(indexed, 2)

        # The metadata is intact, but the configuration extent has been damaged.
        image = bytearray(before)
        image[8192] ^= 1
        damaged.write_bytes(image)
        assert subprocess.run([runner, damaged, "0"], timeout=5).returncode == 2
        assert damaged.read_bytes() == image

        # Valid checksums alone cannot authorize a mismatched checkpoint.
        image = bytearray(before)
        offset, length = struct.unpack_from("<QQ", image, 32)
        struct.pack_into("<Q", image, offset + 8, 3)
        image[:64] = descriptor(2, offset, bytes(image[offset:offset + length]))
        damaged.write_bytes(image)
        assert subprocess.run([runner, damaged, "0"], timeout=5).returncode == 7
        assert damaged.read_bytes() == image
        # Invalid directory order and out-of-range extents must fail even
        # when the manifest itself has a correct checksum.
        for field, value in ((16 + 40, 1), (16 + 16, offset), (16 + 24, 2**64 - 1)):
            image = bytearray(before)
            struct.pack_into("<Q", image, offset + field, value)
            image[:64] = descriptor(2, offset, bytes(image[offset:offset + length]))
            damaged.write_bytes(image)
            assert subprocess.run([runner, damaged, "0"], timeout=5).returncode == 2
            assert damaged.read_bytes() == image
        assert subprocess.run([runner, indexed], timeout=5).returncode == 3
        assert indexed.read_bytes() == before
        subprocess.run([reference, path], check=True, timeout=5)
        store.write([("batches", 2, b"truncated", None)], 2)
        assert subprocess.run([reference, path], timeout=5).returncode == 3
        assert store.clock() == 2
        assert store.read("learned", 0, 3) == state
        assert not store.read("results", 2, 2)
    finally:
        store.close()
    if not importing:
        pytest.skip("all but the import of an earlier runner's store was tested: that needs the kernels indexed_pages and old_stores")
