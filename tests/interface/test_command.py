"""The program `elisa-agent` and the Python command read and write the same home."""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest

from nca import agents
from nca.abi import Contract, Manifest
from nca.agents import Lock, Package
from nca.objects import Primitive, Store


def package_folder(folder: Path) -> tuple[Package, ...]:
    store = Store()
    packages = tuple(Package(name, distribution, version, store.put(Primitive(
        Manifest(name, "1.0.0", Contract(("text.v1",), "word.v1"), 1.0), "example:make", size=1)))
        for name, distribution, version in (("counter", None, "2"), ("reader", "nca-reader", "1.0")))
    weights = folder.with_name("weights")
    weights.write_bytes(b"weights")
    agents.write_package_folder(folder, store, packages, [weights])
    return packages


def test_both_commands_share_a_home(agent_library: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
                                    capsys: pytest.CaptureFixture[str]) -> None:
    home, folder = tmp_path / "home", tmp_path / "packages"
    packages = package_folder(folder)
    monkeypatch.setenv("ELISA_AGENT_HOME", str(home))

    def native(*words: str, folders: str = str(folder)) -> tuple[int, str, str]:
        ended = subprocess.run([agent_library / "elisa-agent", *words], capture_output=True, text=True, check=False,
                               env=dict(os.environ, ELISA_AGENT_PACKAGES=folders))
        return ended.returncode, ended.stdout, ended.stderr

    def python(*words: str) -> tuple[int, str, str]:
        status = agents.main(words)
        return status, *capsys.readouterr()

    assert native("list") == python("list") == (0, "", "")
    assert native("create", "native") == (0, "created agent native with 2 packages\n", "")
    lock = Lock(agents.core_version(), packages)
    assert (home / "agents/native/agent.lock").read_text() == lock.text()
    assert Lock.read(home / "agents/native/agent.lock") == lock
    kept, offered = ({path.name: path.read_bytes() for path in (place / "store").iterdir()} for place in (home, folder))
    assert kept == offered and all(package.ref in Store.open(home / "store") for package in packages)
    assert [path.read_bytes() for path in (home / "blobs/sha256").iterdir()] == [b"weights"]

    monkeypatch.setattr(agents, "installed", lambda store: packages)
    assert python("create", "python") == (0, "created agent python with 2 packages\n", "")
    assert native("list") == python("list") == (0, "native  2 packages\npython  2 packages\n", "")
    for name in ("native", "python", "stranger"):
        assert native("export", name)[:2] == (python("export", name)[:2] if name != "stranger" else (1, ""))
    assert native("packages") == python("packages")
    refusal = python("create", "Upper")
    assert native("create", "Upper")[0] == refusal[0] == 1

    copied = tmp_path / "copied.lock"
    copied.write_text(Lock("9", (*packages, Package("missing", None, None, packages[0].ref))).text())
    assert native("install", "--name", "other", str(copied)) == python("install", "--name", "other", str(copied))
    copied.write_text(lock.text())
    assert native("install", "--name=other", str(copied)) == (0, "installed agent other with 2 packages\n", "")
    host = ["--", "sh", "-c", 'basename "$ELISA_AGENT_STATE"; exit 3']
    assert native("spawn", "python", *host) == (3, "1\n", "")
    assert python("spawn", "python", *host)[0] == 3
    assert native("spawn", "python", *host) == (3, "3\n", "")
    assert native("spawn", "python", *host, folders="")[0] == 1
