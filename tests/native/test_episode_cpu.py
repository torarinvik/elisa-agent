"""The sustained CPU command must account for every requested observation format."""

import os
import runpy
import subprocess
import sys
from pathlib import Path

import pytest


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


def test_inverse_and_storage_controls_require_native_execution() -> None:
    result = controls("inverse fit", "read associations", "prefetch selection", "prefetch replay", "dictionary writes", "bound writes", "indexed record")
    assert result.returncode == 1
    for provider in ("residency:dependent", "residency:prefetch", "residency:groups", "planning:installed_inverse", "planning:changing_inverse", "planning:inverse",
                     "page_journal:indexed_changes", "page_journal:indexed_bound", "page_journal:record_eviction",
                     "page_journal:fixed_eviction", "page_journal:fixed_forced_eviction",
                     "page_journal:payload_forced_eviction", "page_journal:native_forced_eviction", "page_journal:forced_eviction", "page_journal:record_turnover"):
        rows = [row for row in result.stdout.splitlines() if f"`{provider}`" in row]
        assert len(rows) == 1
        assert "native execution is disabled" in rows[0]


def test_failed_process_cannot_pass_with_compliant_samples(monkeypatch: pytest.MonkeyPatch,
                                                            capsys: pytest.CaptureFixture[str]) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    workloads = runpy.run_path(str(script))["workloads"]
    report = '{"within_budget": true, "samples": [{"outside_percent": 0.5, "mean_batch_ms": 1}]}'
    failed = subprocess.CompletedProcess(["python"], 1, report, "cleanup failed")
    monkeypatch.setattr(subprocess, "run", lambda *args, **kwargs: failed)
    assert workloads(["planning:installed_inverse"]) == 1
    assert "cleanup failed" in capsys.readouterr().out
