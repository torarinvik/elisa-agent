"""Manifests in expert libraries (THEORY §93): written in Elisa, read and checked by the core, decoded by Python."""

import os
import subprocess
from collections.abc import Iterator
from itertools import accumulate
from pathlib import Path
from types import ModuleType

import pytest

from nca import native
from nca.abi import Calls, Contract, Manifest
from nca.native import manifests

HERE = Path(__file__).parent

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")


def tools() -> tuple[Path, Path]:
    compiler, runtime = os.environ.get("ELISA_STAGE1"), os.environ.get("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to build expert libraries")
    return Path(compiler), Path(runtime)


@pytest.fixture(scope="module")
def folder(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """Libraries the core accepts in `accepted/`, and in `refused/` those it refuses."""
    compiler, runtime = tools()
    root = tmp_path_factory.mktemp("manifests")
    sources = {"accepted": {"described": HERE / "described.elisa", "slotted": HERE / "slotted.elisa"},
               "refused": {"refused": HERE / "refused.elisa", "unexported": HERE / "unexported.elisa",
                           "undescribed": HERE.parent / "native" / "expert.elisa"}}
    for group, named in sources.items():
        (root / group).mkdir()
        for name, source in named.items():
            native.build_expert(compiler, source, runtime, root / group / f"{name}.so")
    return root


@pytest.fixture
def kernel() -> Iterator[ModuleType]:
    module = native.load("episodes")
    if module is None:
        pytest.skip("the episodes kernel is not built")
    module.keep_libraries(0)
    yield module
    module.keep_libraries(0)


def test_codec(tmp_path: Path) -> None:
    compiler, runtime = tools()
    program = tmp_path / "codec"
    subprocess.run([compiler, *native.compile_flags(), "-emit", "exe", "-o", program, HERE / "codec.elisa"],
                   check=True, timeout=120)
    failed = subprocess.run([program], timeout=10).returncode
    assert failed == 0, f"codec check {failed} failed"


def test_plain_manifest(folder: Path, kernel: ModuleType) -> None:
    described = manifests.read(folder / "accepted" / "described.so")
    assert described.manifest == Manifest("example.first", "1.0", Contract(("example.value",), "example.byte"),
                                          cost=2.0, effects=frozenset())
    assert described.entries == ("nca_step_v1",)
    assert described.abi == 1


def test_manifest_with_slots_and_type_variables(folder: Path, kernel: ModuleType) -> None:
    described = manifests.read(folder / "accepted" / "slotted.so")
    assert described.manifest == Manifest(
        "example.mapping", "2", Contract(("seq[?a]",), "seq[?b]", ((("?a",), "?b"),)), cost=0.5,
        calls=(Calls(0.0, 1.0),), expected_calls=(Calls(0.0, 0.75),), effects=None)
    assert described.abi == 3


def test_longer_manifest_than_the_room_offered(folder: Path, kernel: ModuleType, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(manifests, "_ROOM", 8)
    assert manifests.read(folder / "accepted" / "slotted.so").manifest.module_id == "example.mapping"


@pytest.mark.parametrize(("library", "reason"), [
    ("refused", "UnknownVersion"), ("unexported", "MissingEntry"), ("undescribed", "Undescribed"),
    ("absent", "Unopened")])
def test_refused_libraries(folder: Path, kernel: ModuleType, library: str, reason: str) -> None:
    with pytest.raises(manifests.RefusedLibrary) as refused:
        manifests.read(folder / "refused" / f"{library}.so")
    assert refused.value.reason == reason


def test_discovery_by_reference(folder: Path, kernel: ModuleType) -> None:
    found = manifests.discovered(folder / "accepted")
    assert sorted(found.found) == ["example.first@1.0", "example.mapping@2"]
    assert found.found["example.first@1.0"].library == (folder / "accepted" / "described.so").resolve()
    assert found.refused == {}


def test_discovery_records_refusals(folder: Path, kernel: ModuleType) -> None:
    refused = manifests.discovered(folder / "refused")
    assert refused.found == {}
    assert {library.name: reason for library, reason in refused.refused.items()} == {
        "refused.so": "UnknownVersion", "unexported.so": "MissingEntry", "undescribed.so": "Undescribed"}


def test_discovery_skips_other_files_and_refuses_duplicates(folder: Path, kernel: ModuleType, tmp_path: Path) -> None:
    library = (folder / "accepted" / "described.so").read_bytes()
    (tmp_path / "a.so").write_bytes(library)
    (tmp_path / "b.dylib").write_bytes(library)
    (tmp_path / "notes.txt").write_text("not a library")
    (tmp_path / "inner.so").mkdir()
    found = manifests.discovered(tmp_path)
    assert {reference: described.library.name for reference, described in found.found.items()} == {
        "example.first@1.0": "a.so"}
    assert {library.name: reason for library, reason in found.refused.items()} == {
        "b.dylib": "Duplicate", "inner.so": "Unopened"}


def test_discovery_orders_packed_paths_by_bytes(tmp_path: Path, kernel: ModuleType) -> None:
    assert not manifests.discovered(tmp_path).refused
    # More than the insertion-sort threshold, including a complete path prefix.
    names = ["é.so", "a.so.so", "a.so", "z.dylib", *[f"shared-prefix-{i}.so" for i in range(35)]]
    for name in reversed(names):
        (tmp_path / name).mkdir()
    result = kernel.discover_libraries(native.library_path(tmp_path))
    paths = sorted(native.library_path(path) for path in tmp_path.iterdir())
    assert bytes(result["paths"]) == b"".join(paths)
    assert list(result["path_ends"]) == list(accumulate(map(len, paths)))
    assert list(result["manifest_ends"]) == [0] * len(paths)
    assert list(result["refusals"]) == [kernel.ManifestError.variants.index("Unopened") + 1] * len(paths)


def test_discovery_of_a_missing_folder(tmp_path: Path, kernel: ModuleType) -> None:
    with pytest.raises(manifests.RefusedLibrary) as refused:
        manifests.discovered(tmp_path / "absent")
    assert refused.value.reason == "UnreadableFolder"


def test_discovery_keeps_libraries_under_the_resident_limit(folder: Path, kernel: ModuleType) -> None:
    kernel.keep_libraries(1)
    manifests.discovered(folder / "accepted")
    assert kernel.keep_libraries(5) == 1


def test_reading_keeps_libraries_under_the_resident_limit(folder: Path, kernel: ModuleType) -> None:
    libraries = [folder / "accepted" / "described.so", folder / "accepted" / "slotted.so"]
    for library in libraries:
        manifests.read(library)
    assert kernel.keep_libraries(0) == 0
    assert kernel.keep_libraries(1) == 0
    for library in libraries:
        manifests.read(library)
        assert kernel.keep_libraries(1) == 1


def test_resident_libraries_keep_their_own_paths(folder: Path, kernel: ModuleType, tmp_path: Path) -> None:
    """A library stays found by its path after the caller's copy is gone, and through evictions."""
    copies = [tmp_path / f"copy{index}.so" for index in range(3)]
    for copy in copies:
        copy.write_bytes((folder / "accepted" / "described.so").read_bytes())
    kernel.keep_libraries(2)
    for copy in copies:
        manifests.read(copy)
    assert kernel.keep_libraries(2) == 2
    # The two most recent stay open: reading them again opens nothing more.
    for copy in copies[1:]:
        manifests.read(Path(str(copy)))
        assert kernel.keep_libraries(2) == 2
    manifests.read(copies[0])
    assert kernel.keep_libraries(3) == 2
    for copy in copies:
        manifests.read(copy)
    assert kernel.keep_libraries(3) == 3


def test_damaged_bytes() -> None:
    with pytest.raises(ValueError):
        manifests.decoded(b"NCAM\x02\x00\x00\x00")
    with pytest.raises(ValueError):
        manifests.decoded(b"NCAM\x01\x00\x00")
