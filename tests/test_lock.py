"""`requirements.lock` is exactly what `uv.lock` pins for an installed core."""

from __future__ import annotations

import shutil
import subprocess
from itertools import product
from pathlib import Path

import pytest
from packaging.markers import Marker

ROOT = Path(__file__).resolve().parent.parent
EXPORT = ("export", "--frozen", "--offline", "--no-default-groups", "--group", "build",
          "--no-emit-project", "--no-header")


def requirements(text: str) -> list[str]:
    """The lines of a requirements file below its leading comment."""
    lines = text.splitlines()
    first = next((index for index, line in enumerate(lines) if not line.startswith("#")),
                 len(lines))
    return lines[first:]


PYTHONS = ("3.11.0", "3.12.0", "3.13.0", "3.14.0", "3.15.0", "3.16.0")
SYSTEMS = ("linux", "darwin", "win32")
MACHINES = ("x86_64", "aarch64", "arm64", "AMD64")


def pins(text: str) -> list[tuple[str, tuple[bool, ...], list[str]]]:
    """Each pinned package, the environments that install it, and its hashes.

    Versions of uv write the same condition in different words, so a condition is compared by where it holds."""
    pinned = []
    for entry in "\n".join(requirements(text)).replace("\\\n", " ").splitlines():
        if not entry or entry.lstrip().startswith("#"):
            continue
        words, *hashes = entry.split("--hash=")
        name, _, condition = words.partition(";")
        marker = Marker(condition) if condition.strip() else None
        where = tuple(marker is None or marker.evaluate(
            {"python_full_version": python, "python_version": python.rpartition(".")[0], "sys_platform": system,
             "platform_machine": machine}) for python, system, machine in product(PYTHONS, SYSTEMS, MACHINES))
        pinned.append((name.strip(), where, [digest.strip() for digest in hashes]))
    return pinned


def test_requirements_lock_matches_uv_lock() -> None:
    uv = shutil.which("uv")
    if uv is None:
        pytest.skip("uv is not installed")
    exported = subprocess.run([uv, *EXPORT], cwd=ROOT, check=True, capture_output=True,
                              text=True).stdout
    committed = (ROOT / "requirements.lock").read_text()
    assert pins(committed) == pins(exported), (
        "requirements.lock is stale; regenerate it as the README describes")


def test_every_locked_requirement_is_pinned_by_hash() -> None:
    pinned = pins((ROOT / "requirements.lock").read_text())
    assert pinned
    assert all("==" in name and hashes and all(digest.startswith("sha256:") for digest in hashes)
               for name, _, hashes in pinned)
    assert any(name.startswith("hatchling==") for name, _, _ in pinned)


def test_conditions_are_compared_by_where_they_hold() -> None:
    linux, intel, arm = "sys_platform == 'linux'", "platform_machine == 'x86_64'", "platform_machine == 'aarch64'"
    entry = "a==1 ; {} \\\n    --hash=sha256:0"
    apart = entry.format(f"({intel} and {linux}) or ({arm} and {linux})")
    joined = entry.format(f"({intel} or {arm}) and {linux}")
    assert pins(apart) == pins(joined)
    for other in (joined.replace("a==1", "a==2"), joined.replace("sha256:0", "sha256:1"),
                  joined.replace("'linux'", "'darwin'")):
        assert pins(joined) != pins(other)
