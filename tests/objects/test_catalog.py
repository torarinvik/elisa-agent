"""Packages from an index: record choice, validation and verified blobs."""

import hashlib
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

from installers import Installers

from nca import agents, catalog

REAL = sys.executable
WEIGHTS = b"weights" * 5000
COMMIT = "a" * 40


def record(version: str = "1.2.0", **changes: Any) -> dict[str, Any]:
    blob = {"name": "small/model.bin", "sha256": hashlib.sha256(WEIGHTS).hexdigest(),
            "bytes": len(WEIGHTS), "sources": [{"url": "https://example.invalid/model.bin"}],
            "license": "CC-BY-4.0", "attribution": "Somebody 2025", "optional": False}
    extra = dict(blob, name="large.bin", optional=True, sources=[
        {"huggingface": "someone/model", "revision": "b" * 40, "file": "large.bin"}])
    return {"elisa-package": 1, "name": "reader", "version": version, "summary": "Reads.",
            "code": {"git": "https://example.invalid/reader", "commit": COMMIT, "license": "MIT"},
            "requires": {"core": ">=0.1.0", "python": ">=3.11"}, "contributes": ["reader"],
            "blobs": [blob, extra], **changes}


def publish(index: Path, *records: dict[str, Any]) -> None:
    for entry in records:
        path = index / "packages" / entry["name"] / f"{entry['version']}.json"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(entry))
    for command in (["init", "--quiet"], ["add", "-A"],
                    ["-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit",
                     "--quiet", "--allow-empty", "-m", "publish"]):
        subprocess.run(["git", "-C", str(index), *command], check=True)


@pytest.fixture
def installers(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Installers:
    made = Installers(tmp_path / "programs")
    made.serve(WEIGHTS)
    made.offers("other", "reader")
    monkeypatch.setenv("PATH", made.path)
    monkeypatch.setattr(sys, "executable", str(made.python))
    return made


@pytest.fixture
def root(tmp_path: Path, installers: Installers, monkeypatch: pytest.MonkeyPatch) -> Path:
    index = tmp_path / "index-origin"
    index.mkdir()
    publish(index, record("1.2.0"), record("1.10.0"))
    monkeypatch.setenv("ELISA_AGENT_HOME", str(tmp_path / "home"))
    monkeypatch.setenv("ELISA_AGENT_INDEX", str(index))
    return tmp_path / "home"


def test_add_takes_the_highest_version_and_only_required_blobs(
        root: Path, capfd: pytest.CaptureFixture[str]) -> None:
    assert agents.main(["add", "reader"]) == 0
    shown = capfd.readouterr().out
    assert "added reader 1.10.0 at aaaaaaaaaaaa" in shown
    assert "small/model.bin: CC-BY-4.0; Somebody 2025" in shown
    kept = agents.blob(hashlib.sha256(WEIGHTS).hexdigest())
    assert kept.read_bytes() == WEIGHTS and len(list(kept.parent.iterdir())) == 1
    assert json.loads((root / "added" / "reader.json").read_text())["version"] == "1.10.0"
    assert agents.main(["add", "reader@1.2.0", "--with", "large.bin"]) == 0
    assert agents.main(["add", "reader@9.9.9"]) == 1
    assert agents.main(["add", "reader", "--with", "missing.bin"]) == 1
    assert agents.main(["add", "absent"]) == 1


def test_a_blob_that_does_not_match_its_record_is_never_admitted(
        root: Path, installers: Installers, capfd: pytest.CaptureFixture[str]) -> None:
    for served in (WEIGHTS[:-1], WEIGHTS + b"x", WEIGHTS[:-1] + b"X"):
        installers.serve(served)
        assert agents.main(["add", "reader"]) == 1
        said = capfd.readouterr().err
        assert "do not match the record" in said or "larger than" in said
        assert not list((root / "blobs" / "sha256").iterdir())
    assert not (root / "added").exists()


def test_the_index_copy_follows_new_versions_but_not_another_index(
        root: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    assert agents.main(["add", "reader"]) == 0
    publish(tmp_path / "index-origin", record("2.0.0"))
    assert catalog.add(root, "reader")["version"] == "2.0.0"
    other = tmp_path / "other-index"
    other.mkdir()
    publish(other, record("3.0.0"))
    monkeypatch.setenv("ELISA_AGENT_INDEX", str(other))
    assert agents.main(["add", "reader"]) == 1


@pytest.mark.parametrize("changes, problem", [
    ({"code": {"git": "https://example.invalid/r", "commit": "main"}}, "commit of 40"),
    ({"code": {"git": "http://example.invalid/r", "commit": COMMIT}}, "https"),
    ({"code": {"git": "/somewhere/local", "commit": COMMIT}}, "https"),
    ({"requires": {"core": "==0.1.0"}}, "requires.core"),
    ({"blobs": [{"name": "../escape", "sha256": "0" * 64, "bytes": 1, "sources": [],
                 "optional": True}]}, "blob name"),
    ({"blobs": [{"name": "w.bin", "sha256": "0" * 64, "bytes": 1, "sources": [],
                 "optional": False}]}, "has no source"),
    ({"blobs": [{"name": "w.bin", "sha256": "0" * 64, "bytes": 1, "optional": False,
                 "sources": [{"url": "http://example.invalid/w.bin"}]}]}, "not an https"),
    ({"blobs": [{"name": "w.bin", "sha256": "0" * 64, "bytes": 1, "optional": False,
                 "sources": [{"huggingface": "a/b", "revision": "main", "file": "w"}]}]},
     "exact revision"),
])
def test_records_that_could_not_be_installed_exactly_are_refused(
        changes: dict[str, Any], problem: str) -> None:
    with pytest.raises(ValueError, match=problem):
        catalog.validate(record(**changes), local=False)


def test_a_local_index_may_name_code_by_local_path() -> None:
    local = record(code={"git": "/somewhere/local", "commit": COMMIT})
    catalog.validate(local, local=True)
    assert catalog.source_url(record()["blobs"][1]["sources"][0]) == (
        "https://huggingface.co/someone/model/resolve/" + "b" * 40 + "/large.bin")


def test_a_package_installed_from_a_working_checkout_is_never_replaced(
        root: Path, installers: Installers, capfd: pytest.CaptureFixture[str]) -> None:
    installers.holds("reader==0.1", checkout=True)
    assert agents.main(["add", "reader"]) == 1
    assert "working checkout" in capfd.readouterr().err
    assert not installers.installs and not (root / "blobs").exists()


def test_a_package_that_does_not_contribute_what_it_says_is_refused(
        root: Path, installers: Installers, capfd: pytest.CaptureFixture[str]) -> None:
    installers.offers("read", "readers")
    assert agents.main(["add", "reader"]) == 1
    assert "was installed but does not contribute reader" in capfd.readouterr().err
    assert not (root / "blobs").exists() and not (root / "added").exists()


def test_a_package_for_a_newer_core_is_refused(root: Path, tmp_path: Path, installers: Installers,
                                               capfd: pytest.CaptureFixture[str]) -> None:
    publish(tmp_path / "index-origin", record("3.0.0", requires={"core": ">=99.1"}))
    assert agents.main(["add", "reader"]) == 1
    assert f"reader 3.0.0 needs core >=99.1, this is {agents.core_version()}" in capfd.readouterr().err
    assert not installers.installs


def test_a_missing_git_is_named(root: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
                                capfd: pytest.CaptureFixture[str]) -> None:
    monkeypatch.setenv("PATH", str(tmp_path / "programs"))
    assert agents.main(["add", "reader"]) == 1
    assert capfd.readouterr().err == "error: git clone failed: git is needed and cannot be started\n"


def test_a_missing_interpreter_is_named(root: Path, tmp_path: Path) -> None:
    with pytest.raises(ValueError, match="absent is needed and cannot be started"):
        catalog.add(root, "reader", python=str(tmp_path / "absent"))


@pytest.mark.parametrize("kind, direct, status", [
    ("checkout", '{"url": "file:///x", "dir_info": {"editable": true}}', 1),
    ("folder", '{"url": "file:///x", "dir_info": {}}', 0),
    ("built", '{"url": "https://x", "vcs_info": {"vcs": "git"}}', 0), ("indexed", None, 0), ("absent", None, 0)])
def test_an_environment_tells_how_a_package_was_installed(
        kind: str, direct: str | None, status: int, root: Path, tmp_path: Path, installers: Installers) -> None:
    site = tmp_path / "site"
    if kind != "absent":
        information = site / "reader-0.1.dist-info"
        information.mkdir(parents=True)
        (information / "METADATA").write_text("Metadata-Version: 2.1\nName: reader\nVersion: 0.1\n")
        if direct is not None:
            (information / "direct_url.json").write_text(direct)
    # The questions go to a real interpreter that sees this folder too, and the installs to the stand-in.
    question = f"import sys; sys.path.insert(0, {str(site)!r})\n"
    installers.program("python", f"""case "$3" in
*entry_points*) echo reader ;;
*) exec "{REAL}" -I -c "{question}$3" "$4" ;;
esac""")
    assert agents.main(["add", "reader"]) == status
    assert bool(installers.installs) == (status == 0)
