"""The program `elisa-agent` and the Python command are one: they answer alike and keep the same home."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path
from typing import NamedTuple

import pytest
from installers import Installers

from nca import agents
from nca.abi import Contract, Manifest
from nca.agents import Lock, Package
from nca.objects import Primitive, Store

HELD = (("counter", None, "2"), ("reader", "nca-reader", "1.0"))


def contributed(store: Store) -> tuple[Package, ...]:
    return tuple(Package(name, distribution, version, store.put(Primitive(
        Manifest(name, "1.0.0", Contract(("text.v1",), "word.v1"), 1.0), "example:make", size=1)))
        for name, distribution, version in HELD)


class Ended(NamedTuple):
    status: int
    output: str
    errors: str


class Commands:
    """Both commands in one home. ``both`` checks that they answer alike."""

    def __init__(self, program: Path, folder: Path, capfd: pytest.CaptureFixture[str]) -> None:
        self.program, self.folder, self.capfd = program, folder, capfd

    def native(self, *words: str, folders: str | None = None) -> Ended:
        offered = str(self.folder) if folders is None else folders
        ended = subprocess.run([self.program, *words], capture_output=True, text=True, check=False,
                               env=dict(os.environ, ELISA_AGENT_PACKAGES=offered))
        return Ended(ended.returncode, ended.stdout, ended.stderr)

    def python(self, *words: str) -> Ended:
        self.capfd.readouterr()
        return Ended(agents.main(words), *self.capfd.readouterr())

    def both(self, *words: str) -> Ended:
        answer = self.native(*words)
        assert self.python(*words) == answer
        return answer


@pytest.fixture
def commands(agent_library: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
             capfd: pytest.CaptureFixture[str]) -> Commands:
    store, folder, weights = Store(), tmp_path / "packages", tmp_path / "weights"
    weights.write_bytes(b"weights")
    agents.write_package_folder(folder, store, contributed(store), [weights])
    monkeypatch.setattr(agents, "installed", contributed)
    monkeypatch.setenv("ELISA_AGENT_HOME", str(tmp_path / "home"))
    return Commands(agent_library / "elisa-agent", folder, capfd)


def test_both_commands_share_a_home(commands: Commands, tmp_path: Path) -> None:
    home, packages = tmp_path / "home", contributed(Store())
    assert commands.both("list") == (0, "", "")
    assert commands.native("create", "native") == (0, "created agent native with 2 packages\n", "")
    lock = Lock(agents.core_version(), packages)
    assert (home / "agents/native/agent.lock").read_text() == lock.text()
    assert Lock.read(home / "agents/native/agent.lock") == lock
    kept, offered = ({path.name: path.read_bytes() for path in (place / "store").iterdir()}
                     for place in (home, commands.folder))
    assert kept == offered and all(package.ref in Store.open(home / "store") for package in packages)
    assert [path.read_bytes() for path in (home / "blobs/sha256").iterdir()] == [b"weights"]

    assert commands.python("create", "python") == (0, "created agent python with 2 packages\n", "")
    assert commands.both("list") == (0, "native  2 packages\npython  2 packages\n", "")
    assert commands.both("export", "native") == commands.both("export", "python") == (0, lock.text(), "")
    assert commands.both("packages").output.splitlines()[0] == f"counter  None 2  {packages[0].ref}"

    copied = tmp_path / "copied.lock"
    copied.write_text(Lock("9", (*packages, Package("missing", None, None, packages[0].ref))).text())
    assert "package missing" in commands.both("install", "--name", "other", str(copied)).errors
    copied.write_text(lock.text())
    assert commands.native("install", "--name=other", str(copied)) == (0, "installed agent other with 2 packages\n", "")
    host = ["--", "sh", "-c", 'basename "$ELISA_AGENT_STATE"; exit 3']
    assert commands.native("spawn", "python", *host) == (3, "1\n", "")
    assert commands.python("spawn", "python", *host) == (3, "2\n", "")
    assert commands.both("resume", "python", "2", *host) == (3, "2\n", "")
    assert commands.native("spawn", "python", *host, folders="").status == 1


@pytest.mark.parametrize("words, status, said", [
    ((), 2, "name a command"), (("start",), 2, "name a command"), (("--help",), 0, ""), (("add", "-h"), 0, ""),
    (("list", "all"), 2, "takes no such argument"), (("create",), 2, "lacks an argument"),
    (("create", "Upper"), 1, "agent Upper is not an agent name"), (("export", "stranger"), 1, "agent stranger does not exist"),
    (("spawn", "stranger", "--", "true"), 1, "agent stranger does not exist"), (("spawn", "stranger"), 2, "lacks an argument"),
    (("spawn", "stranger", "--"), 2, "lacks an argument"), (("resume", "stranger", "first", "--", "true"), 2, "a whole number"),
    (("install", "a", "b", "--name", "c"), 2, "takes no such argument"), (("install", "a", "--name"), 2, "lacks an argument"),
    (("install", "/no/such.lock", "--name", "c"), 1, "agent c cannot be read or written"),
    (("add",), 2, "lacks an argument"), (("add", "@1"), 2, "lacks an argument"), (("add", "a@"), 2, "lacks an argument"),
    (("add", "a", "b"), 2, "takes no such argument"), (("add", "a", "--without", "b"), 2, "takes no such argument")])
def test_both_commands_refuse_alike(words: tuple[str, ...], status: int, said: str, commands: Commands) -> None:
    answer = commands.both(*words)
    assert answer.status == status and said in answer.errors and (status == 0) == bool(answer.output)


def test_both_commands_add_a_package(commands: Commands, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    installers = Installers(tmp_path / "programs")
    installers.serve(b"small")
    installers.offers("reader")
    (tmp_path / "programs/python3").symlink_to(installers.python)
    monkeypatch.setenv("PATH", installers.path)
    monkeypatch.setattr(sys, "executable", "python3")
    index = tmp_path / "index"
    (index / "packages/reader").mkdir(parents=True)
    blobs = [{"name": name, "sha256": hashlib.sha256(b"small").hexdigest(), "bytes": 5, "license": "MIT", "optional": optional,
              "sources": [{"url": "https://example.invalid/small"}]} for name, optional in (("small", False), ("extra", True))]
    (index / "packages/reader/1.0.0.json").write_text(json.dumps({
        "elisa-package": 1, "name": "reader", "version": "1.0.0", "contributes": ["reader"], "blobs": blobs,
        "code": {"git": "https://example.invalid/reader", "commit": "a" * 40, "license": "MIT"}}))
    for words in (("init", "--quiet"), ("add", "."), ("-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-qm", "1")):
        subprocess.run(["git", "-C", index, *words], check=True)
    monkeypatch.setenv("ELISA_AGENT_INDEX", str(index))

    assert commands.both("add", "reader@1.0.0", "--with", "extra") == (
        0, "added reader 1.0.0 at aaaaaaaaaaaa\n  code: MIT\n  small: MIT\n  extra: MIT\n",
        "warning: reader 1.0.0 has no lock, so its dependencies are not pinned\n")
    assert "no optional blob named absent" in commands.both("add", "reader", "--with=absent").errors
    assert "has no reader 2.0" in commands.both("add", "reader@2.0").errors
    assert "has no package other" in commands.both("add", "other").errors
    assert commands.both("add", "reader", f"--python={tmp_path}/absent").status == 1
    asked = f"pip install --python python3 git+https://example.invalid/reader@{'a' * 40}"
    assert installers.installs == [asked, asked]
