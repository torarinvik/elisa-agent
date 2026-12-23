"""Packages with a lock: exactly the pinned files are installed, or nothing."""

import base64
import hashlib
import json
import re
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path
from typing import Any

import pytest

from installers import Installers

from nca import agents, catalog

GIT = ("git", "-c", "user.name=t", "-c", "user.email=t@example.invalid")
# A build backend kept in the package itself, so building needs nothing installed.
BUILDER = '''
import zipfile

def build_wheel(wheel_directory, config_settings=None, metadata_directory=None):
    version = open("VERSION").read().strip()
    name, information = f"reader-{version}-py3-none-any.whl", f"reader-{version}.dist-info"
    with zipfile.ZipFile(f"{wheel_directory}/{name}", "w") as wheel:
        wheel.writestr("reader.py", f"VERSION = '{version}'\\n")
        wheel.writestr(f"{information}/METADATA",
                       f"Metadata-Version: 2.1\\nName: reader\\nVersion: {version}\\n")
        wheel.writestr(f"{information}/WHEEL", "Wheel-Version: 1.0\\nGenerator: reader\\n"
                       "Root-Is-Purelib: true\\nTag: py3-none-any\\n")
        wheel.writestr(f"{information}/entry_points.txt", "[nca.packages]\\nreader = reader:VERSION\\n")
        wheel.writestr(f"{information}/RECORD", "")
    return name
'''
PROJECT = ('[build-system]\nrequires = []\nbuild-backend = "builder"\nbackend-path = ["."]\n'
           '[project]\nname = "reader"\ndynamic = ["version"]\n')


def wheel(links: Path, version: str, value: str = "pinned") -> str:
    """Write the wheel of the dependency ``held`` and return its SHA-256."""
    information = f"held-{version}.dist-info"
    files = {"held.py": f"VERSION = '{version}'\nVALUE = '{value}'\n",
             f"{information}/METADATA": f"Metadata-Version: 2.1\nName: held\nVersion: {version}\n",
             f"{information}/WHEEL": "Wheel-Version: 1.0\nGenerator: held\n"
                                     "Root-Is-Purelib: true\nTag: py3-none-any\n"}
    listed = "".join(
        f"{name},sha256="
        f"{base64.urlsafe_b64encode(hashlib.sha256(text.encode()).digest()).rstrip(b'=').decode()}"
        f",{len(text)}\n" for name, text in files.items())
    path = links / f"held-{version}-py3-none-any.whl"
    with zipfile.ZipFile(path, "w") as archive:
        for name, text in files.items():
            archive.writestr(zipfile.ZipInfo(name), text)
        archive.writestr(zipfile.ZipInfo(f"{information}/RECORD"),
                         listed + f"{information}/RECORD,,\n")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def release(package: Path, version: str, lock: str) -> dict[str, Any]:
    """Commit ``version`` of the package with ``lock`` and return its record."""
    package.mkdir(exist_ok=True)
    for name, text in (("pyproject.toml", PROJECT), ("builder.py", BUILDER),
                       ("VERSION", version + "\n"), ("requirements.lock", lock)):
        (package / name).write_text(text)
    subprocess.run([*GIT, "init", "--quiet", str(package)], check=True)
    subprocess.run([*GIT, "-C", str(package), "add", "-A"], check=True)
    subprocess.run([*GIT, "-C", str(package), "commit", "--quiet", "-m", version], check=True)
    commit = subprocess.run([*GIT, "-C", str(package), "rev-parse", "HEAD"], check=True,
                            capture_output=True, text=True).stdout.strip()
    return {"elisa-package": 1, "name": "reader", "version": version, "summary": "Reads.",
            "code": {"git": str(package), "commit": commit, "license": "MIT"},
            "requires": {"core": ">=0.1.0"}, "contributes": ["reader"], "blobs": [],
            "lock": {"file": "requirements.lock", "sha256": hashlib.sha256(lock.encode()).hexdigest()}}


def publish(index: Path, *records: dict[str, Any]) -> None:
    for entry in records:
        path = index / "packages" / "reader" / f"{entry['version']}.json"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(entry))
    subprocess.run([*GIT, "init", "--quiet", str(index)], check=True)
    subprocess.run([*GIT, "-C", str(index), "add", "-A"], check=True)
    subprocess.run([*GIT, "-C", str(index), "commit", "--quiet", "-m", "publish"], check=True)


@pytest.fixture
def root(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    monkeypatch.setenv("ELISA_AGENT_HOME", str(tmp_path / "home"))
    monkeypatch.setenv("ELISA_AGENT_INDEX", str(tmp_path / "index"))
    return tmp_path / "home"


def standing_in(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, *, uv: bool = True) -> Installers:
    installers = Installers(tmp_path / "programs", uv=uv)
    installers.holds("held==1.0", "other==2")
    installers.offers("reader")
    monkeypatch.setenv("PATH", installers.path)
    monkeypatch.setattr(sys, "executable", str(installers.python))
    return installers


@pytest.mark.parametrize("uv", [True, False])
def test_a_locked_package_is_installed_by_hash_and_then_without_resolving(
        uv: bool, root: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    installers = standing_in(tmp_path, monkeypatch, uv=uv)
    publish(tmp_path / "index", release(tmp_path / "reader", "1.0.0", "held==1.0\n"))
    assert agents.main(["add", "reader"]) == 0
    pinned, built = installers.installs
    command = f"pip install --python {installers.python}" if uv else "-m pip install"
    alone = "--offline --no-sources" if uv else "--no-index"
    found = re.fullmatch(rf"{command} --require-hashes --only-binary :all: --constraint (\S+)/held.txt "
                         r"--requirement \1/source/requirements.lock", pinned)
    assert found and built == f"{command} {alone} --no-deps --no-build-isolation {found[1]}/source"
    assert not Path(found[1]).exists()


@pytest.mark.parametrize("lock", [
    "requirements.lock", {"file": "requirements.lock"},
    {"file": "../requirements.lock", "sha256": "0" * 64},
    {"file": "/requirements.lock", "sha256": "0" * 64},
    {"file": "requirements.lock", "sha256": "0" * 63},
    {"file": "requirements.lock", "sha256": "0" * 64, "url": "https://example.invalid"},
])
def test_a_malformed_lock_is_refused(tmp_path: Path, lock: Any) -> None:
    entry = dict(release(tmp_path / "reader", "1.0.0", ""), lock=lock,
                 code={"git": "https://example.invalid/reader", "commit": "a" * 40})
    with pytest.raises(ValueError, match="lock needs"):
        catalog.validate(entry, local=False)


def test_a_lock_that_differs_from_its_record_installs_nothing(
        root: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str]) -> None:
    entry = release(tmp_path / "reader", "1.0.0", "")
    entry["lock"]["sha256"] = hashlib.sha256(b"another lock").hexdigest()
    publish(tmp_path / "index", entry)
    installers = standing_in(tmp_path, monkeypatch)
    assert agents.main(["add", "reader"]) == 1
    assert not installers.installs
    assert "does not match the SHA-256 in its record" in capsys.readouterr().err
    assert not (root / "added").exists()


def test_a_package_without_a_lock_says_its_dependencies_are_not_pinned(
        root: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str]) -> None:
    entry = release(tmp_path / "reader", "1.0.0", "")
    del entry["lock"]
    publish(tmp_path / "index", entry)
    installers = standing_in(tmp_path, monkeypatch)
    assert agents.main(["add", "reader"]) == 0
    assert installers.installs == [f"pip install --python {installers.python} "
                                   f"git+{(tmp_path / 'reader').as_uri()}@{entry['code']['commit']}"]
    warnings = capsys.readouterr().err.splitlines()
    assert warnings == ["warning: reader 1.0.0 has no lock, so its dependencies are not pinned"]


@pytest.mark.parametrize("tool", ["uv", "pip"])
def test_only_the_pinned_bytes_are_installed_and_held_versions_stay(
        tool: str, root: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str]) -> None:
    uv = shutil.which("uv")
    if tool == "uv" and uv is None:
        pytest.skip("uv is not installed")
    environment, links = tmp_path / "environment", tmp_path / "links"
    links.mkdir()
    subprocess.run([uv, "venv", "--quiet", "--offline", "--python", sys.executable, str(environment)]
                   if tool == "uv" else [sys.executable, "-m", "venv", str(environment)],
                   check=True)
    python = str(environment / "bin" / "python")
    for name, value in (("UV_OFFLINE", "1"), ("UV_NO_INDEX", "1"), ("UV_NO_CACHE", "1"),
                        ("UV_FIND_LINKS", str(links)), ("PIP_NO_INDEX", "1"),
                        ("PIP_FIND_LINKS", str(links)), ("PIP_DISABLE_PIP_VERSION_CHECK", "1")):
        monkeypatch.setenv(name, value)
    monkeypatch.setattr(sys, "executable", python)
    if tool == "pip":
        monkeypatch.setenv("PATH", "/usr/bin:/bin")

    def holds(statement: str) -> str:
        done = subprocess.run([python, "-c", statement], capture_output=True, text=True,
                              check=False)
        return done.stdout.strip() if done.returncode == 0 else "absent"

    first = f"held==1.0 --hash=sha256:{wheel(links, '1.0')}\n"
    second = f"held==2.0 --hash=sha256:{wheel(links, '2.0')}\n"
    publish(tmp_path / "index", release(tmp_path / "reader", "1.0.0", first),
            release(tmp_path / "reader", "2.0.0", second))

    wheel(links, "1.0", value="altered")
    assert agents.main(["add", "reader@1.0.0"]) == 1
    assert "differs from its hash is refused" in capsys.readouterr().err
    assert holds("import held") == "absent" and holds("import reader") == "absent"
    assert not (root / "added").exists()

    wheel(links, "1.0")
    assert agents.main(["add", "reader@1.0.0"]) == 0
    assert holds("import held, reader; print(held.VALUE, reader.VERSION)") == "pinned 1.0.0"

    assert agents.main(["add", "reader@2.0.0"]) == 1
    assert "would change a version this environment already holds" in capsys.readouterr().err
    assert holds("import held, reader; print(held.VERSION, reader.VERSION)") == "1.0 1.0.0"
    assert json.loads((root / "added" / "reader.json").read_text())["version"] == "1.0.0"
