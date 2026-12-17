"""The sustained CPU command must account for every requested observation format."""

import os
import subprocess
import sys
from pathlib import Path


def controls(*filters: str) -> subprocess.CompletedProcess[str]:
    root = Path(__file__).resolve().parents[2]
    # Reach argument validation without compiling a kernel or accepting a fallback.
    environment = dict(os.environ, NCA_NATIVE="0", PYTHONPATH=str(root / "src"))
    return subprocess.run([sys.executable, str(root / "benchmarks" / "episode_cpu.py"), "--workloads", *filters],
                          env=environment, capture_output=True, text=True, timeout=15)


def test_unmatched_filter_fails_before_running_any_workload() -> None:
    for filters in (["unknown-workload"], ["planning", "unknown-workload"], [""]):
        result = controls(*filters)
        assert result.returncode == 2
        assert "No workload matches" in result.stderr
        assert not result.stdout


def test_goal_controls_validate_entries_and_refuse_disabled_native_execution() -> None:
    result = controls("goal inference")
    assert result.returncode == 1
    for prefix in ("", "encoded_", "labeled_", "changing_", "fresh_", "finite_", "reachable_"):
        rows = [row for row in result.stdout.splitlines() if f"`planning:{prefix}watching`" in row]
        assert len(rows) == 1
        assert "native execution is disabled" in rows[0]
