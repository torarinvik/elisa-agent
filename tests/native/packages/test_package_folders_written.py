"""Folders of packages that an Elisa program and Python write, against the layout that an agent home has."""

import hashlib
import json
import os
import random
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from nca import agents, native
from nca.agents import Package
from nca.objects import Attestation, Composite, Store


@pytest.fixture(scope="module")
def program(tmp_path_factory: pytest.TempPathFactory) -> Path:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    built = tmp_path_factory.mktemp("folders") / "folders"
    subprocess.run([compiler, *native.compile_flags(), "-O2", "-emit", "exe", "-o", built,
                    Path(__file__).with_name("folders.elisa")], check=True, timeout=180)
    return built


def files(folder: Path) -> dict[str, bytes]:
    return {str(path.relative_to(folder)): path.read_bytes() for path in folder.rglob("*") if path.is_file()}


def lock(packages: list[Package]) -> bytes:
    """The list as Python's own encoder writes it."""
    rows = [{"name": package.name, "distribution": package.distribution, "version": package.version, "ref": package.ref}
            for package in sorted(packages, key=lambda package: package.name)]
    return (json.dumps({"elisa-agent-lock": 1, "core": {"name": "nca", "version": core()}, "packages": rows}, indent=2) + "\n").encode()


def core() -> str:
    text = (Path(__file__).parents[3] / "src/nca/native/homes/core_version.elisa.inc").read_text()
    return text.split('CoreVersion: sview = "')[1].split('"')[0]


def layout(store: Store, packages: list[Package], blobs: list[Path]) -> dict[str, bytes]:
    """Every file that a folder of these should have."""
    return {"agent.lock": lock(packages),
            **{f"store/{reference.removeprefix('sha256:')}.json": store.encoding(reference) for reference in store.references()},
            **{f"blobs/sha256/{hashlib.sha256(blob.read_bytes()).hexdigest()}": blob.read_bytes() for blob in blobs}}


def test_a_program_writes_a_folder_and_reads_it_back(program: Path, tmp_path: Path) -> None:
    weights = tmp_path / "weights"
    weights.write_bytes(b"\0weights" * 20_000)
    store = Store()
    part = store.put(Composite("part", "1", ()))
    whole = store.put(Composite("whole", "1", (part,)))
    store.put(Attestation(whole, "example.audit", {}))
    packages = [Package("example.whole", "example-dist", "2.0", whole), Package('example."part" ø', None, None, part)]
    subprocess.run([program, "make", tmp_path / "made", weights], check=True, timeout=30)
    assert files(tmp_path / "made") == layout(store, packages, [weights])
    agents.write_package_folder(tmp_path / "python", store, packages, [weights])
    assert files(tmp_path / "python") == files(tmp_path / "made")
    printed = subprocess.run([program, "read", tmp_path / "python"], check=True, timeout=30, capture_output=True, text=True).stdout
    assert printed.splitlines() == [f"core\t{core()}", f'example."part" ø\t-\t-\t{part}', f"example.whole\texample-dist\t2.0\t{whole}"]


def test_a_name_reaches_the_drive_after_the_contents(program: Path, tmp_path: Path) -> None:
    """A power cut leaves no name on contents that the drive lacks, and takes no name away that a program was told of."""
    if not shutil.which("cc"):
        pytest.skip("the library that watches the calls needs a C compiler")
    folder, weights, calls = tmp_path.resolve() / "made", tmp_path / "weights", tmp_path / "calls"
    weights.write_bytes(b"weights")
    library, kind = tmp_path / "watched", "-dynamiclib" if sys.platform == "darwin" else "-shared"
    subprocess.run(["cc", kind, "-fPIC", "-o", library, Path(__file__).with_name("watched_files.c"), "-ldl"], check=True, timeout=60)
    preload = "DYLD_INSERT_LIBRARIES" if sys.platform == "darwin" else "LD_PRELOAD"
    subprocess.run([program, "make", folder, weights], check=True, timeout=30,
                   env={**os.environ, preload: str(library), "WATCHED_FILES": str(calls)})
    told = [line.split("\t") for line in calls.read_text().splitlines()]
    written = [folder / "agent.lock", *(folder / "store").iterdir()]
    assert len(written) == 4
    for path in written:
        named = next(place for place, call in enumerate(told) if call[0] == "named" and call[2] == str(path))
        assert ["kept", told[named][1], str(path.stat().st_size)] in told[:named]
        assert ["kept", str(path.parent), "0"] in told[named:]


def test_random_folders_have_the_layout(program: Path, tmp_path: Path) -> None:
    source = random.Random(11)
    names = ["a", "a.b", "a-b", "Z", "ø", "漢字", "\U0001f600", "\uffff", "quote\"\\", "\x01\x7f", ""]
    for turn in range(12):
        store, blobs = Store(), []
        parts = [store.put(Composite(f"part {place}", str(turn), ())) for place in range(source.randrange(1, 9))]
        packages = [Package(name, source.choice((None, "example-dist", "ø")), source.choice((None, "1.0")), source.choice(parts))
                    for name in source.sample(names, source.randrange(len(names)))]
        for place in range(source.randrange(3)):
            blobs.append(tmp_path / f"blob {turn} {place}")
            blobs[-1].write_bytes(source.randbytes(source.choice((0, 1, 65_536, 200_001))))
        folder = tmp_path / "folders" / str(turn)
        agents.write_package_folder(folder, store, packages, blobs)
        assert files(folder) == layout(store, packages, blobs)
        read = subprocess.run([program, "read", folder], check=True, timeout=30, capture_output=True).stdout.split(b"\n")
        assert len(read) == len(packages) + 2 or any("\n" in package.name for package in packages)
        # Writing again changes nothing, and a later list takes the place of the earlier one.
        agents.write_package_folder(folder, store, packages[:1], blobs)
        assert files(folder) == layout(store, packages[:1], blobs)


def test_refused_packages_write_nothing(tmp_path: Path) -> None:
    store, folder = Store(), tmp_path / "folder"
    package = store.put(Composite("whole", "1", ()))
    claim = store.put(Attestation(package, "example.audit", {}))
    for packages, reason in (([Package("a", None, None, package)] * 2, "twice"), ([Package("a", None, None, claim)], "another kind"),
                             ([Package("a", None, None, "sha256:" + "0" * 64)], "lacks the packages a")):
        with pytest.raises(ValueError, match=reason):
            agents.write_package_folder(folder, store, packages)
        assert not folder.exists()
    with pytest.raises(OSError):
        agents.write_package_folder(folder, store, [Package("a", None, None, package)], [tmp_path / "absent"])
    assert not (folder / "agent.lock").exists()


def test_a_folder_must_hold_what_it_lists(program: Path, tmp_path: Path) -> None:
    store = Store()
    package = store.put(Composite("whole", "1", ()))
    claim = store.put(Attestation(package, "example.audit", {}))
    listed = Package("a", None, None, package)
    agents.write_package_folder(tmp_path, store, [listed])
    for text, status in ((lock([listed, listed]), 41), (lock([Package("a", None, None, claim)]), 42), (b"{}", 46),
                         (lock([Package("a", None, None, "sha256:" + "0" * 64)]), 47), (lock([Package("a", None, None, "a")]), 47)):
        (tmp_path / "agent.lock").write_bytes(text)
        assert subprocess.run([program, "read", tmp_path], check=False, timeout=30).returncode == status
    (tmp_path / "agent.lock").unlink()
    assert subprocess.run([program, "read", tmp_path], check=False, timeout=30).returncode == 44
