"""Expert packages installed from an index of pinned records.

The index is a git repository holding one immutable record per published
package version, ``packages/NAME/VERSION.json``. A record names the code by a
git location and an exact commit, and each weight or data file by its
SHA-256 and byte count with the places it can be fetched from. Commits and
digests are the identity; locations only say where to fetch.

``add`` updates a local copy of the index in the agent home, installs the
code at the pinned commit into the running environment and admits every
required blob, refusing bytes that do not match the record. It refuses a
package that is installed editable, so a working checkout is never replaced
by its published version.

A record may name a ``lock``: a requirements file in the package at that
commit, with the file's SHA-256, pinning by hash every dependency the package
adds to the core's. ``add`` then installs exactly those files and resolves
nothing else, and refuses a lock that would change the version of anything
the environment already holds. Without a lock the installer resolves the
dependencies, and ``add`` says that they are not pinned.

The index location is ``$ELISA_AGENT_INDEX``, else the public index. A local index may
name code by local path, for development; a remote one must name ``https``
locations.

The index itself is not yet signed: a published version cannot be altered
without changing its commit or digests, but whoever controls the index can
publish a new version. The local copy only ever moves forward.
"""

from __future__ import annotations

import importlib
import json
import os
import sys
from collections.abc import Sequence
from pathlib import Path
from typing import Any

from nca import native

PUBLIC_INDEX = "https://github.com/torarinvik/elisa-agent-index"


def index_location() -> str:
    return os.environ.get("ELISA_AGENT_INDEX") or PUBLIC_INDEX


def _asked(function: str, *arguments: object) -> Any:
    kernel = native.required("homes")
    try:
        return getattr(kernel, function)(*arguments)
    except kernel.HomeError as error:
        raise RuntimeError("git cannot be started" if error.variant == "Program" else
                           "the index cannot be read or written") from error


def refresh(root: Path, location: str) -> Path:
    """Bring the local copy of the index at ``location`` up to date.

    The copy only fast-forwards, so an index whose history was rewritten is
    refused instead of followed.
    """
    if problem := _asked("refresh_index", os.fsencode(root), os.fsencode(location)):
        raise RuntimeError(problem.decode(errors="replace"))
    return root / "index"


def source_url(source: Any) -> str:
    """The ``https`` address a blob source names."""
    url = _asked("source_address", json.dumps(source).encode()).decode()
    if not url:
        raise ValueError(f"blob source {source!r} is neither a url nor a huggingface "
                         "repository with an exact revision and file")
    if not url.startswith("https://"):
        raise ValueError(f"blob source {url} is not an https address")
    return url


def validate(record: Any, *, local: bool) -> None:
    """Refuse a record ``add`` could not install exactly as written."""
    if problem := _asked("record_problem", json.dumps(record).encode(), local):
        raise ValueError(problem.decode())


def find(index: Path, name: str, version: str | None, *, local: bool) -> dict[str, Any]:
    """The record of ``name`` at ``version``, or at its highest version."""
    if version == "":
        raise ValueError(f"{name}@ is not a package name and version")
    found = _asked("find_record", os.fsencode(index), name.encode(errors="replace"), (version or "").encode(errors="replace"), local)
    if found["problem"]:
        raise ValueError(found["problem"].decode(errors="replace"))
    return json.loads(found["record"])


def add(root: Path, name: str, version: str | None = None, wanted: Sequence[str] = (), *,
        python: str | None = None) -> dict[str, Any]:
    """Install package ``name`` from the index, for the interpreter ``python`` or else the running one, with its
    required blobs and the optional blobs named in ``wanted``. Returns its record."""
    added = _asked("add_package", os.fsencode(root), os.fsencode(index_location()), name.encode(errors="replace"),
                   (version or "").encode(errors="replace"), b"".join(blob.encode() + b"\0" for blob in wanted),
                   os.fsencode(python or sys.executable), b"=https")
    if added["problem"]:
        raise ValueError(added["problem"].decode(errors="replace"))
    if added["warning"]:
        print(f"warning: {added['warning'].decode()}", file=sys.stderr)
    importlib.invalidate_caches()
    return json.loads(added["record"])


def notices(record: dict[str, Any]) -> list[str]:
    """What the licences of a record's parts oblige a user to be told."""
    lines = [f"code: {record['code'].get('license') or 'no licence stated'}"]
    for blob in record["blobs"]:
        lines.append(f"{blob['name']}: {blob.get('license') or 'no licence stated'}"
                     + (f"; {blob['attribution']}" if blob.get("attribution") else ""))
    return lines
