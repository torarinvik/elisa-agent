"""Manifests in expert libraries (THEORY §93): written in Elisa, read and checked by the core, decoded by Python."""

import os
import subprocess
from collections.abc import Iterator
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
    assert sorted(found) == ["example.first@1.0", "example.mapping@2"]
    assert found["example.first@1.0"].library == folder / "accepted" / "described.so"
    with pytest.raises(manifests.RefusedLibrary):
        manifests.discovered(folder / "refused")


def test_reading_keeps_libraries_under_the_resident_limit(folder: Path, kernel: ModuleType) -> None:
    libraries = [folder / "accepted" / "described.so", folder / "accepted" / "slotted.so"]
    for library in libraries:
        manifests.read(library)
    assert kernel.keep_libraries(0) == 0
    assert kernel.keep_libraries(1) == 0
    for library in libraries:
        manifests.read(library)
        assert kernel.keep_libraries(1) == 1


def test_damaged_bytes() -> None:
    with pytest.raises(ValueError):
        manifests.decoded(b"NCAM\x02\x00\x00\x00")
    with pytest.raises(ValueError):
        manifests.decoded(b"NCAM\x01\x00\x00")
