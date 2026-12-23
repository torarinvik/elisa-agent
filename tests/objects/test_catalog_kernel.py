"""Package records and the copy of their index: the kernel against the same rules in Python."""

from __future__ import annotations

import copy
import json
import subprocess
from collections.abc import Callable
from pathlib import Path
from random import Random
from typing import Any

import catalog_reference as reference
import pytest

from nca import catalog, native

SOUND: dict[str, Any] = {
    "elisa-package": 1, "name": "reader", "version": "1.2.0",
    "code": {"git": "https://example.invalid/reader", "commit": "a" * 40, "license": "MIT"},
    "requires": {"core": ">=0.1.0"}, "contributes": ["reader"], "lock": {"file": "locks/a.txt", "sha256": "c" * 64},
    "blobs": [{"name": "small/model.bin", "sha256": "0" * 64, "bytes": 7, "optional": False,
               "sources": [{"url": "https://example.invalid/model.bin"}]},
              {"name": "large.bin", "sha256": "1" * 64, "bytes": 9, "optional": True, "sources": [
                  {"huggingface": "someone/model", "revision": "b" * 40, "file": "deep/large.bin"}]}]}
VALUES = (None, True, False, 0, 1, -3, 2.5, "", "a", "A", "a/b", "a//b", "../a", "a/", "/a", "é", "x" * 65, "1", "1.2", "1.2.3.4",
          "1.2.3.4.5", "1.", ".1", "a" * 40, "0" * 64, "A" * 40, ">=1", ">=", "==1", "https://a", "http://a", "/local", [], ["a"], [1], {},
          {"url": "http://a"}, {"file": "a", "sha256": "0" * 64}, {"core": ">=1.0"}, {"core": 1})


def outcome(act: Callable[[], Any]) -> tuple[str, Any]:
    try:
        return "", act()
    except (ValueError, AttributeError, TypeError) as error:
        return "refused", str(error) if isinstance(error, ValueError) else ""


def places(value: Any, path: tuple[Any, ...] = ()) -> list[tuple[Any, ...]]:
    inner = value.items() if isinstance(value, dict) else enumerate(value) if isinstance(value, list) else ()
    return [path, *(place for key, part in inner for place in places(part, (*path, key)))]


@pytest.mark.parametrize("seed", range(1500))
def test_records_are_judged_as_the_reference_does(seed: int) -> None:
    random, record = Random(seed), copy.deepcopy(SOUND)
    for _ in range(random.choice((0, 1, 1, 1, 2))):
        *path, last = random.choice([place for place in places(record) if place])
        holder = record
        for key in path:
            holder = holder[key]
        if random.random() < .25:
            del holder[last]
        else:
            holder[last] = copy.deepcopy(random.choice(VALUES))
    local = random.random() < .5
    expected = outcome(lambda: reference.validate(record, local=local))
    found = outcome(lambda: catalog.validate(record, local=local))
    assert found[0] == expected[0]
    if expected[1] and "blob source {" not in expected[1] and "blob source " not in expected[1]:
        assert found[1] == expected[1]


@pytest.mark.parametrize("source", [*VALUES, SOUND["blobs"][0]["sources"][0], SOUND["blobs"][1]["sources"][0]])
def test_addresses_match_the_reference(source: Any) -> None:
    assert outcome(lambda: catalog.source_url(source)) == outcome(lambda: reference.source_url(source))


def test_versions_go_by_their_numbers(tmp_path: Path) -> None:
    def padded(version: str) -> tuple[int, ...]:
        """The reference orders tuples, where 1.2 comes before 1.2.0. To the kernel they are the same version."""
        return (reference._numbers(version) + (0, 0, 0))[:4]

    kernel, random = native.required("homes"), Random(5)
    drawn = [".".join(random.choice(("0", "1", "2", "10", "010", "9" * 25)) for _ in range(random.randint(1, 4))) for _ in range(60)]
    for left in drawn:
        for right in drawn:
            assert kernel.version_before(left, right) == (padded(left) < padded(right))
    folder = tmp_path / "packages" / "reader"
    folder.mkdir(parents=True)
    for version in ("1.2.0", "1.10.0", "0.9", "2.0.0", "notes", "1.2.3.4.5"):
        (folder / f"{version}.json").write_text(json.dumps(dict(SOUND, version=version)))
    (folder / "3.0.json").write_text(json.dumps(SOUND))
    for name, version in (("reader", None), ("reader", "1.10.0"), ("reader", "7"), ("reader", "x"), ("absent", None), ("Up", None),
                          ("reader", "0.9"), ("../reader", None), ("reader", "notes")):
        def asked(module: Any, name: str = name, version: str | None = version) -> Any:
            return module.find(tmp_path, name, version, local=False)
        found, expected = outcome(lambda: asked(catalog)), outcome(lambda: asked(reference))
        assert found[0] == expected[0]
        assert found == expected or "None" in expected[1] or "describes" in found[1]



def test_two_spellings_of_one_version_have_a_fixed_order(tmp_path: Path) -> None:
    folder = tmp_path / "packages" / "reader"
    folder.mkdir(parents=True)
    for version in ("1.2.0", "1.2", "1.2.0.0", "1.1.9"):
        (folder / f"{version}.json").write_text(json.dumps(dict(SOUND, version=version)))
    assert catalog.find(tmp_path, "reader", None, local=False)["version"] == "1.2.0.0"
    with pytest.raises(ValueError, match="it has 1.1.9, 1.2, 1.2.0, 1.2.0.0"):
        catalog.find(tmp_path, "reader", "3", local=False)


def test_the_copy_of_an_index_only_moves_forward(tmp_path: Path) -> None:
    origin, home = tmp_path / "origin", tmp_path / "home"

    def git(*words: str) -> None:
        subprocess.run(["git", "-C", str(origin), "-c", "user.name=t", "-c", "user.email=t@example.invalid", *words], check=True,
                       capture_output=True)

    def published(text: str, *how: str) -> None:
        (origin / "note").write_text(text)
        git("add", "-A")
        git("commit", "--quiet", "-m", text, *how)

    with pytest.raises(RuntimeError, match="git clone failed: "):
        catalog.refresh(home, str(tmp_path / "nowhere"))
    origin.mkdir()
    git("init", "--quiet")
    published("one")
    assert (catalog.refresh(home, str(origin)) / "note").read_text() == "one"
    published("two")
    assert (catalog.refresh(home, str(origin)) / "note").read_text() == "two"
    with pytest.raises(RuntimeError, match="follows another location"):
        catalog.refresh(home, str(tmp_path / "elsewhere"))
    published("another two", "--amend")
    with pytest.raises(RuntimeError, match="git pull failed: "):
        catalog.refresh(home, str(origin))
    assert (home / "index" / "note").read_text() == "two"
