"""Check native recovery against independently encoded, immutable store images."""

import os
import struct
import subprocess
import sys
from pathlib import Path

import pytest

from standalone_runtime import STAGE0_PROGRAM, embedded_runtime
from storage_format import checksum, descriptor


@pytest.fixture(scope="module", params=["-O0", "-O2"])
def level(request: pytest.FixtureRequest) -> str:
    return str(request.param)


@pytest.fixture(scope="module")
def stage0(tmp_path_factory: pytest.TempPathFactory, level: str) -> Path:
    program = tmp_path_factory.mktemp("storage") / "inspect"
    source = Path(__file__).parents[1] / "native/storage_roots.elisa"
    compiler = os.getenv("ELISACORE_BIN")
    if not compiler:
        pytest.skip("set ELISACORE_BIN for Stage0 storage")
    runtime = embedded_runtime(program.parent, level)
    obj = program.with_suffix(".o")
    subprocess.run([compiler, level, "-emit", "obj", "-o", obj, source], check=True, timeout=25)
    subprocess.run(["cc", *STAGE0_PROGRAM, obj, runtime, "-lm", "-o", program], check=True, timeout=15)
    subprocess.run([program], check=True, timeout=5)
    return program


@pytest.fixture(scope="module")
def stage1(tmp_path_factory: pytest.TempPathFactory, level: str) -> Path:
    program = tmp_path_factory.mktemp("storage") / "inspect"
    source = Path(__file__).parents[1] / "native/storage_roots.elisa"
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler or not os.getenv("ELISA_RUNTIME_OBJ"):
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ for native recovery tests")
    subprocess.run([compiler, level, "-Wnever-leak=strict", "-emit", "exe", "-o", program, source],
                   check=True, timeout=25)
    subprocess.run([program], check=True, timeout=5)
    return program


@pytest.fixture(scope="module", params=["stage0", "stage1"])
def program(request: pytest.FixtureRequest, level: str) -> Path:
    # Both dynamically selected fixtures depend on the same optimization level.
    return Path(request.getfixturevalue(request.param))


def stage0_program(tmp_path: Path, name: str) -> Path:
    compiler = os.getenv("ELISACORE_BIN")
    runtime = os.getenv("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISACORE_BIN and ELISA_RUNTIME_OBJ for Stage0 storage")
    source = Path(__file__).with_name(name + ".elisa")
    obj = tmp_path / (name + ".o")
    program = tmp_path / name
    subprocess.run([compiler, "-O2", "-emit", "obj", "-o", obj, source], check=True, timeout=25)
    subprocess.run(["cc", *STAGE0_PROGRAM, obj, runtime, "-o", program], check=True, timeout=15)
    return program


def test_stage0_root_recovery(tmp_path: Path) -> None:
    check_recovery(tmp_path, [stage0_program(tmp_path, "recovery")])


@pytest.mark.parametrize("stage", [0, 1])
def test_publication_cleanup_and_retry(tmp_path: Path, stage: int) -> None:
    if stage == 0:
        program = stage0_program(tmp_path, "publication")
    else:
        compiler = os.getenv("ELISA_STAGE1")
        if not compiler or not os.getenv("ELISA_RUNTIME_OBJ"):
            pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ for native publication")
        program = tmp_path / "publication"
        source = Path(__file__).with_name("publication.elisa")
        subprocess.run([compiler, "-Wnever-leak=strict", "-O2", "-emit", "exe", "-o", program, source],
                       check=True, timeout=25)
    before = set(tmp_path.iterdir())
    subprocess.run([program], cwd=tmp_path, timeout=5, check=True)
    assert set(tmp_path.iterdir()) - before == {tmp_path / "store"}
    initial, update = bytes([1, 2, 3]), bytes([4, 5])
    even = descriptor(0, 8192, initial)
    odd = descriptor(1, 8192 + len(initial), update)
    assert (tmp_path / "store").read_bytes() == even.ljust(4096, b"\0") + odd.ljust(4096, b"\0") + initial + update


def test_native_root_recovery(tmp_path: Path, program: Path) -> None:
    check_recovery(tmp_path, [program, tmp_path / "store"])


def check_recovery(tmp_path: Path, command: list[Path]) -> None:
    path = tmp_path / "store"
    older = b"123456789"
    newer = bytes(range(256)) * 33 + b"tail"
    even = descriptor(2, 8192, older)
    odd = descriptor(3, 8192 + len(older), newer)

    def inspect(first: bytes, second: bytes, data: bytes, expected: int) -> None:
        image = first.ljust(4096, b"\0") + second.ljust(4096, b"\0") + data
        path.write_bytes(image)
        assert subprocess.run(command, cwd=tmp_path, timeout=5).returncode == expected
        assert path.read_bytes() == image

    inspect(even, odd, older + newer + b"unpublished", 3)
    inspect(even, odd[:37], older + newer, 2)
    inspect(even, b"", older, 2)
    inspect(even, descriptor(5, 8201, newer), older + newer, 102)
    inspect(b"", b"", older, 100)
    inspect(even, odd, older + newer[:-1], 100)
    inspect(even, odd, older + newer[:-1] + b"!", 100)
    inspect(even, descriptor(3, 8201, newer, version=2), older + newer, 101)
    inspect(descriptor(4, 8192, older), odd, older + newer, 4)
    inspect(descriptor(4, 2**63, older), odd, older + newer, 100)

    # A high logical offset must not wrap to the valid-looking data at 8192.
    offset = (1 << 32) + 8192
    with path.open("wb") as stream:
        stream.write(descriptor(2, offset, older))
        stream.seek(8192)
        stream.write(b"wrongpage")
        stream.seek(offset)
        stream.write(older)
    assert subprocess.run(command, cwd=tmp_path, timeout=5).returncode == 2


def test_publish_and_retry(tmp_path: Path, program: Path) -> None:
    check_publication(tmp_path / "store", program, program)


def test_cross_compiler_publication(tmp_path: Path, stage0: Path, stage1: Path) -> None:
    check_publication(tmp_path / "forward", stage0, stage1)
    check_publication(tmp_path / "reverse", stage1, stage0)
    assert (tmp_path / "forward").read_bytes() == (tmp_path / "reverse").read_bytes()


def check_publication(path: Path, creator: Path, updater: Path) -> None:
    def commit(program: Path, operation: str, payload: bytes, status: int) -> None:
        assert subprocess.run([program, path, operation, payload], timeout=5).returncode == status

    commit(creator, "create", b"origin", 0)
    initial = path.read_bytes()
    assert initial == descriptor(0, 8192, b"origin").ljust(8192, b"\0") + b"origin"
    commit(updater, "create", b"replacement", 103)
    assert path.read_bytes() == initial

    # A process stopped between flushing the data and publishing its root.
    with path.open("ab") as stream:
        stream.write(b"orphan")
    assert subprocess.run([updater, path], timeout=5).returncode == 0
    data = b"x" * 9000
    commit(updater, "first", data, 1)
    published = path.read_bytes()
    assert published[4096:4160] == descriptor(1, len(initial) + 6, data)
    assert published[8192:] == b"originorphan" + data
    commit(creator, "first", data, 1)
    commit(creator, "first", b"y" * len(data), 102)
    commit(creator, "rival", b"other", 102)
    assert path.read_bytes() == published
    commit(creator, "next", b"newest", 2)
    latest = path.read_bytes()
    assert latest[:64] == descriptor(2, len(published), b"newest")
    assert latest[64:] == published[64:] + b"newest"
    commit(updater, "first", data, 102)
    assert path.read_bytes() == latest
    assert subprocess.run([updater, path], timeout=5).returncode == 2


def test_competing_publishers(tmp_path: Path, program: Path) -> None:
    path = tmp_path / "store"
    subprocess.run([program, path, "create", "origin"], check=True, timeout=5)
    with (subprocess.Popen([program, path, "first", "alpha"]) as first,
          subprocess.Popen([program, path, "rival", "bravo"]) as rival):
        outcomes = first.wait(timeout=5), rival.wait(timeout=5)
    assert sorted(outcomes) == [1, 102]
    assert path.read_bytes()[8192:] == (b"originalpha" if outcomes[0] == 1 else b"originbravo")
    assert subprocess.run([program, path], timeout=5).returncode == 1


def test_short_append_preserves_predecessor(tmp_path: Path, program: Path) -> None:
    path = tmp_path / "limited"
    subprocess.run([program, path, "create", "origin"], check=True, timeout=5)
    initial = path.read_bytes()
    # Apply the file-size limit only to the native writer. Ignore SIGXFSZ
    # so the application gets a short write or a failed flush.
    launch = """
import os, resource, signal, sys
signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
limit = os.path.getsize(sys.argv[2]) + 256
resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))
os.execv(sys.argv[1], sys.argv[1:])
"""
    result = subprocess.run([sys.executable, "-c", launch, program, path, "first", "x" * 9000], timeout=5)
    assert result.returncode == 103
    assert path.read_bytes().startswith(initial)
    assert path.stat().st_size <= len(initial) + 256
    subprocess.run([program, path], check=True, timeout=5)
    assert subprocess.run([program, path, "first", "retry"], timeout=5).returncode == 1
    assert subprocess.run([program, path], timeout=5).returncode == 1


def test_writer_waits_for_shared_lock(tmp_path: Path, program: Path) -> None:
    import fcntl

    path = tmp_path / "locked"
    subprocess.run([program, path, "create", "origin"], check=True, timeout=5)
    with path.open("rb") as reader:
        fcntl.flock(reader, fcntl.LOCK_SH)
        with subprocess.Popen([program, path, "first", "after"]) as writer:
            try:
                with pytest.raises(subprocess.TimeoutExpired):
                    writer.wait(timeout=0.25)
                subprocess.run([program, path], check=True, timeout=5)
            finally:
                fcntl.flock(reader, fcntl.LOCK_UN)
            assert writer.wait(timeout=5) == 1


def test_sparse_snapshot_predecessors_and_stale_updates(tmp_path: Path, program: Path) -> None:
    path = tmp_path / "sparse"
    subprocess.run([program, path, "snapshots"], check=True, timeout=5)
    # A checksum alone also accepts a writer that published a zero-filled
    # manifest. Inspect both updates independently of the native decoder.
    image = path.read_bytes()
    for generation in (1, 2):
        slot = 4096 * (generation % 2)
        root = image[slot:slot + 64]
        magic, store, revision, transaction, offset, size, digest, header_crc = struct.unpack("<8s7Q", root)
        assert (magic, store, revision, transaction) == (b"NCAROOT\x01", 42, generation, generation + 1)
        assert checksum(root[:56]) == header_crc
        manifest = image[offset:offset + size]
        assert len(manifest) == size and checksum(manifest) == digest
        assert manifest[:16] == struct.pack("<8sQ", b"NCAPAGE\x02", generation)


def test_short_interior_directory_run(tmp_path: Path, program: Path) -> None:
    path = tmp_path / "runs"
    first = struct.pack("<5Q", 1, 0, 8192, 0, 0)
    tail = b"".join(struct.pack("<5Q", 1, address, 8192, 0, 0) for address in (1, 2))
    for version, expected in ((3, 0), (2, 100)):
        manifest = (b"NCAPAGE" + bytes([version]) + bytes(8) +
                    struct.pack("<3Q", 1, 8192, checksum(first)) +
                    struct.pack("<3Q", 2, 0, checksum(tail)) + tail)
        root = descriptor(0, 8192 + len(first), manifest).ljust(8192, b"\0")
        path.write_bytes(root + first + manifest)
        assert subprocess.run([program, path, "runs"], timeout=5).returncode == expected
        path.write_bytes(root + b"!" + first[1:] + manifest)
        assert subprocess.run([program, path, "runs"], timeout=5).returncode == 100


@pytest.mark.parametrize("variable", ["ELISACORE_BIN", "ELISA_STAGE1"])
def test_snapshot_cannot_override_its_store_and_generation(tmp_path: Path, variable: str) -> None:
    compiler = os.getenv(variable)
    if not compiler:
        pytest.skip(f"set {variable} for checkpoint identity checks")
    recovery = Path(__file__).parents[2] / "src/nca/native/storage/recovery.elisa.inc"
    source = tmp_path / "mixed.elisa"
    source.write_text(f"""include "std:elisacore_runtime.elisa"
include "{recovery}"
def mixed(root: StoreRoot) -> CheckpointVersion:
    CheckpointVersion.Snapshot(1, 2, root)
""")
    obj = source.with_suffix(".o")
    result = subprocess.run([compiler, "-emit", "obj", "-o", obj, source], capture_output=True,
                            text=True, timeout=25)
    assert result.returncode != 0 and not obj.exists()
    assert 'enum constructor "CheckpointVersion.Snapshot" expects 1' in result.stderr


@pytest.mark.parametrize("variable", ["ELISACORE_BIN", "ELISA_STAGE1"])
@pytest.mark.parametrize("owner", ["named", "fresh", "compacted"])
def test_rejects_foreign_branch_tip(tmp_path: Path, variable: str, owner: str) -> None:
    compiler = os.getenv(variable)
    if not compiler:
        pytest.skip(f"set {variable} for branch ownership checks")
    branches = Path(__file__).parents[2] / "src/nca/native/storage/branches.elisa.inc"
    source = tmp_path / "crossed.elisa"
    if owner == "fresh":
        body = """
def crossed(path: cstr, point: PageLookup) -> BranchRead error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
    left = try PageBranches::open_tree[fresh](path, 9, 8192, 3, 4)
    right = try PageBranches::open_tree[fresh](path, 10, 8192, 3, 4)
    tip = PageBranches::tip(&left)
    try PageBranches::read(&right, tip, point, 1)
"""
    else:
        body = """
struct LeftOwner:
    identity: u64

struct RightOwner:
    identity: u64

"""
        if owner == "compacted":
            body += """
def crossed(tree: PageTree[LeftOwner], tip: PageTip[LeftOwner], point: PageLookup) -> BranchRead error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
    roots: PageTip[LeftOwner][1] = [tip]
    kept: RetainedBranches[RightOwner] = try PageBranches::retain_as[LeftOwner, RightOwner](tree, roots[:], 2)
    try PageBranches::read(&kept.tree, tip, point, 1)
"""
        else:
            body += """
def crossed(tip: PageTip[LeftOwner], tree: PageTree[RightOwner]&, point: PageLookup) -> BranchRead error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
    try PageBranches::read(tree, tip, point, 1)
"""
    source.write_text(f'include "std:elisacore_runtime.elisa"\ninclude "{branches}"\n{body}')
    obj = tmp_path / "crossed.o"
    result = subprocess.run([compiler, "-emit", "obj", "-o", obj, source], capture_output=True,
                            text=True, timeout=25)
    assert result.returncode != 0 and not obj.exists()
    if owner == "fresh":
        mismatch = "expects PageTip[$fresh@" if variable == "ELISACORE_BIN" else "expects $fresh@"
        assert "got PageTip[$fresh@" in result.stderr or "got $fresh@" in result.stderr
    else:
        mismatch = ("expects PageTip[RightOwner], got PageTip[LeftOwner]" if variable == "ELISACORE_BIN"
                    else "expects RightOwner, got LeftOwner")
    assert f'argument 2 to "PageBranches.read" {mismatch}' in result.stderr
    assert "LLVM" not in result.stderr
    if owner == "fresh":
        source.write_text(source.read_text().replace("tip(&left)", "tip(&right)"))
        subprocess.run([compiler, "-emit", "obj", "-o", obj, source], check=True, timeout=25)
        assert obj.stat().st_size > 0


def test_native_branches_publish_only_selected_revisions(tmp_path: Path, program: Path) -> None:
    path = tmp_path / "tree"
    initial = b"NCAPAGE\x01" + bytes(8) + struct.pack("<5Q", 1, 0, 8192, 1, checksum(b"*"))
    source = descriptor(0, 8193, initial).ljust(8192, b"\0") + b"*" + initial
    path.write_bytes(source)
    subprocess.run([program, path, "branches"], check=True, timeout=5)
    result = path.read_bytes()
    # Only the selected byte and its one-entry manifest reached disk.
    manifest = b"NCAPAGE\x01" + struct.pack("<6Q", 1, 1, 0, len(source), 1, checksum(b"\x0a"))
    assert result[4096:4160] == descriptor(1, len(source) + 1, manifest)
    assert result[:4096] == source[:4096]
    assert result[4160:] == source[4160:] + b"\x0a" + manifest


def test_raw_branches_reject_catalog(tmp_path: Path, program: Path) -> None:
    path = tmp_path / "catalog"
    initial = b"NCAPAGE\x01" + bytes(8) + struct.pack("<5Q", 0, 0, 8192, 1, checksum(b"*"))
    source = descriptor(0, 8193, initial).ljust(8192, b"\0") + b"*" + initial
    path.write_bytes(source)
    assert subprocess.run([program, path, "branches"], timeout=5).returncode == 102
    assert path.read_bytes() == source
