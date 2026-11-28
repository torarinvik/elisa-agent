"""`requirements.lock` is exactly what `uv.lock` pins for an installed core."""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
EXPORT = ("export", "--frozen", "--offline", "--no-dev", "--group", "build",
          "--no-emit-project", "--no-header")


def requirements(text: str) -> list[str]:
    """The lines of a requirements file below its leading comment."""
    lines = text.splitlines()
    first = next((index for index, line in enumerate(lines) if not line.startswith("#")),
                 len(lines))
    return lines[first:]


def test_requirements_lock_matches_uv_lock() -> None:
    uv = shutil.which("uv")
    if uv is None:
        pytest.skip("uv is not installed")
    exported = subprocess.run([uv, *EXPORT], cwd=ROOT, check=True, capture_output=True,
                              text=True).stdout
    committed = (ROOT / "requirements.lock").read_text()
    assert requirements(committed) == requirements(exported), (
        "requirements.lock is stale; regenerate it as the README describes")


def test_every_locked_requirement_is_pinned_by_hash() -> None:
    entries = "\n".join(requirements((ROOT / "requirements.lock").read_text()))
    entries = entries.replace("\\\n", " ")
    pinned = [line for line in entries.splitlines() if line and not line.lstrip().startswith("#")]
    assert pinned
    assert all("==" in line and "--hash=sha256:" in line for line in pinned)
    assert any(line.startswith("hatchling==") for line in pinned)
