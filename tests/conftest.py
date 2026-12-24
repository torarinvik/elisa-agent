"""What tests in several folders share."""

from __future__ import annotations

import json
import shutil
import subprocess
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

pytest_plugins = ["nca.testing"]

LEAN = Path(__file__).parents[1] / "lean"


def missing_lean_packages() -> list[str]:
    """The packages `lake` would download: those that are absent or at another commit than the manifest names."""
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    missing = []
    for package in manifest["packages"]:
        folder = LEAN / manifest["packagesDir"] / package["name"]
        found = folder.is_dir() and subprocess.run(["git", "-C", folder, "rev-parse", "HEAD"],
                                                   capture_output=True, text=True, check=False).stdout.strip()
        if found != package["rev"]:
            missing.append(package["name"])
    return missing


@pytest.fixture
def lean_replay() -> Callable[[str, str, Any], Any]:
    """Calls a Lean model: `lean_replay(module, script, fixtures)` builds the module and returns the script's answer.

    A test never downloads: it is skipped unless `lake` and all packages of the manifest are there already.
    """
    lake = shutil.which("lake")
    if lake is None:
        pytest.skip("Lean differential checks require the development toolchain")
    if missing := missing_lean_packages():
        pytest.skip(f"Lean differential checks require `lake build` in lean/ first, for {', '.join(missing)}")

    def replay(module: str, script: str, fixtures: Any) -> Any:
        subprocess.run([lake, "build", module], cwd=LEAN, capture_output=True, text=True, check=True, timeout=280)
        result = subprocess.run([lake, "env", "lean", "--run", script], cwd=LEAN, input=json.dumps(fixtures),
                                capture_output=True, text=True, check=True, timeout=280)
        return json.loads(result.stdout)

    return replay
