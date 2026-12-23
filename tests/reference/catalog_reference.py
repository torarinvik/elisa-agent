"""Checks of package records, written in Python: what the tests compare the kernel with."""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

RECORD_VERSION = 1
_NAME = re.compile(r"[a-z0-9][a-z0-9._-]{0,63}")
_VERSION = re.compile(r"[0-9]+(\.[0-9]+){0,3}")
_COMMIT = re.compile(r"[0-9a-f]{40}")
_DIGEST = re.compile(r"[0-9a-f]{64}")
_HUGGINGFACE = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*/[A-Za-z0-9][A-Za-z0-9._-]*")
_FILE = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*(/[A-Za-z0-9][A-Za-z0-9._-]*)*")


def _numbers(version: str) -> tuple[int, ...]:
    return tuple(int(part) for part in version.split("."))


def source_url(source: Any) -> str:
    """The ``https`` address a blob source names."""
    if isinstance(source, dict) and isinstance(source.get("url"), str):
        url = source["url"]
    elif (isinstance(source, dict) and all(isinstance(source.get(key), str)
                                           for key in ("huggingface", "revision", "file"))
          and _HUGGINGFACE.fullmatch(source["huggingface"])
          and _COMMIT.fullmatch(source["revision"]) and _FILE.fullmatch(source["file"])):
        url = (f"https://huggingface.co/{source['huggingface']}/resolve/"
               f"{source['revision']}/{source['file']}")
    else:
        raise ValueError(f"blob source {source!r} is neither a url nor a huggingface "
                         "repository with an exact revision and file")
    if not url.startswith("https://"):
        raise ValueError(f"blob source {url} is not an https address")
    return url


def validate(record: Any, *, local: bool) -> None:
    """Refuse a record ``add`` could not install exactly as written."""
    def need(condition: bool, problem: str) -> None:
        if not condition:
            raise ValueError(f"package record: {problem}")

    need(isinstance(record, dict) and record.get("elisa-package") == RECORD_VERSION,
         f"not an elisa-package record of version {RECORD_VERSION}")
    need(isinstance(record.get("name"), str) and bool(_NAME.fullmatch(record["name"])),
         "name is missing or malformed")
    need(isinstance(record.get("version"), str) and bool(_VERSION.fullmatch(record["version"])),
         "version is not dotted numbers")
    code = record.get("code")
    need(isinstance(code, dict) and isinstance(code.get("git"), str)
         and isinstance(code.get("commit"), str) and bool(_COMMIT.fullmatch(code["commit"])),
         "code needs a git location and a commit of 40 hexadecimal digits")
    need(code["git"].startswith("https://") or (local and Path(code["git"]).is_absolute()),
         "code.git must be an https address")
    contributes = record.get("contributes")
    need(isinstance(contributes, list) and all(isinstance(name, str) for name in contributes),
         "contributes must list entry-point names")
    core = record.get("requires", {}).get("core", ">=0")
    need(isinstance(core, str) and core.startswith(">=")
         and bool(_VERSION.fullmatch(core[2:])), "requires.core must be >=VERSION")
    blobs = record.get("blobs")
    need(isinstance(blobs, list), "blobs must be a list")
    for blob in blobs:
        need(isinstance(blob, dict) and isinstance(blob.get("name"), str)
             and bool(_FILE.fullmatch(blob["name"])), "a blob name is missing or malformed")
        need(isinstance(blob.get("sha256"), str) and bool(_DIGEST.fullmatch(blob["sha256"]))
             and type(blob.get("bytes")) is int and blob["bytes"] > 0
             and isinstance(blob.get("sources"), list)
             and isinstance(blob.get("optional"), bool),
             f"blob {blob['name']} needs sha256, bytes, sources and optional")
        need(blob["optional"] or bool(blob["sources"]),
             f"required blob {blob['name']} has no source")
        for source in blob["sources"]:
            source_url(source)
    names = [blob["name"] for blob in blobs]
    need(len(set(names)) == len(names), "two blobs share a name")
    lock = record.get("lock")
    need("lock" not in record
         or (isinstance(lock, dict) and set(lock) == {"file", "sha256"}
             and isinstance(lock["file"], str) and bool(_FILE.fullmatch(lock["file"]))
             and isinstance(lock["sha256"], str) and bool(_DIGEST.fullmatch(lock["sha256"]))),
         "lock needs exactly file, a relative path, and sha256 of 64 hexadecimal digits")


def find(index: Path, name: str, version: str | None, *, local: bool) -> dict[str, Any]:
    """The record of ``name`` at ``version``, or at its highest version."""
    if not _NAME.fullmatch(name) or (version is not None and not _VERSION.fullmatch(version)):
        raise ValueError(f"{name}@{version} is not a package name and version")
    published = {path.stem: path for path in (index / "packages" / name).glob("*.json")
                 if _VERSION.fullmatch(path.stem)}
    if not published:
        raise ValueError(f"the index has no package {name}")
    chosen = version if version is not None else max(published, key=_numbers)
    if chosen not in published:
        raise ValueError(f"the index has no {name} {chosen}; it has "
                         + ", ".join(sorted(published, key=_numbers)))
    record = json.loads(published[chosen].read_text())
    validate(record, local=local)
    if (record["name"], record["version"]) != (name, chosen):
        raise ValueError(f"{published[chosen]} describes {record['name']} {record['version']}")
    return record
