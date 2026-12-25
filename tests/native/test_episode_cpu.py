"""The sustained CPU command must account for every requested observation format."""

import argparse
import json
import os
import runpy
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

from nca import native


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


def test_causal_installation_and_posterior_require_native_execution() -> None:
    providers = ("graph_installation", "generated_posterior", "encoded_posterior", "flagged_learning")
    result = controls(*(f"causal:{provider}" for provider in providers))
    assert result.returncode == 1
    for provider in providers:
        rows = [line for line in result.stdout.splitlines() if f"`causal:{provider}`" in line]
        assert len(rows) == 1
        assert "native execution is disabled" in rows[0]


def test_goal_controls_validate_entries_and_refuse_disabled_native_execution() -> None:
    result = controls("goal inference")
    assert result.returncode == 1
    for prefix in ("", "encoded_", "labeled_", "changing_", "fresh_", "finite_", "reachable_"):
        rows = [row for row in result.stdout.splitlines() if f"`planning:{prefix}watching`" in row]
        assert len(rows) == 1
        assert "native execution is disabled" in rows[0]


def test_all_execution_streams_require_native_entries(monkeypatch: pytest.MonkeyPatch) -> None:
    benchmarks = Path(__file__).resolve().parents[2] / "benchmarks"
    monkeypatch.syspath_prepend(str(benchmarks))
    streams = runpy.run_path(str(benchmarks / "execution" / "streams.py"))
    providers = {name for name, factory in streams.items() if name.endswith("_execution") and callable(factory)}
    assert providers
    for library in ("EXPERT", "PORT_EXPERT", "SEQUENCE_SOURCE"):
        monkeypatch.setenv(f"NCA_BENCH_{library}", "unused")
    result = controls("execution.streams:")
    assert result.returncode == 1
    for provider in providers:
        rows = [row for row in result.stdout.splitlines() if f"`execution.streams:{provider}`" in row]
        assert len(rows) == 1
        assert "native execution is disabled" in rows[0]


def test_inquiry_rebuilds_require_the_native_learner() -> None:
    result = controls("inquiry rebuild")
    assert result.returncode == 1
    for provider in ("rebuilding", "rebuilding_long"):
        rows = [row for row in result.stdout.splitlines() if f"`learning.inquiry:{provider}`" in row]
        assert len(rows) == 1
        assert "native execution is disabled" in rows[0]


def test_acquisition_controls_require_sources_and_native_execution(monkeypatch: pytest.MonkeyPatch) -> None:
    for library in ("LEARNER", "JUDGE"):
        monkeypatch.setenv(f"NCA_BENCH_{library}", "unused")
    monkeypatch.delenv("NCA_BENCH_SOURCE", raising=False)
    missing = controls("acquisition, native source")
    assert missing.returncode == 1
    assert "not run: set NCA_BENCH_SOURCE" in missing.stdout

    monkeypatch.setenv("NCA_BENCH_SOURCE", "unused")
    disabled = controls("acquisition, native", "acquisition, packed series", "acquisition, source series")
    assert disabled.returncode == 1
    for provider in ("acquiring_source_rows", "acquiring_sourced", "acquiring_fitted", "acquiring_packed_series", "acquiring_source_series"):
        rows = [line for line in disabled.stdout.splitlines() if f"`learning.testing:{provider}`" in line]
        assert len(rows) == 1
        assert "native execution is disabled" in rows[0]


def test_inverse_and_storage_controls_require_native_execution() -> None:
    result = controls("inverse fit", "residency", "read associations", "prefetch selection", "prefetch replay",
                      "dictionary writes", "bound writes", "indexed record", "shared working memory, long history")
    assert result.returncode == 1
    for provider in ("page_journal:shared_long_history", "page_journal:indexed_working_replay", "page_journal:shared_working_replay",
                     "page_journal:fused_points", "page_journal:replayed_points", "residency:points", "residency:point_sweep", "residency:labeled", "residency:captured", "residency:fresh", "residency:dependent", "residency:prefetch", "residency:groups",
                     "residency:lessons", "residency:compact_lessons",
                     "planning:installed_inverse", "planning:changing_inverse", "planning:inverse",
                     "page_journal:indexed_changes", "page_journal:indexed_bound", "page_journal:record_eviction",
                     "page_journal:fixed_eviction", "page_journal:fixed_forced_eviction",
                     "page_journal:mixed_records", "page_journal:mixed_payloads", "page_journal:mixed_columns",
                     "page_journal:payload_forced_eviction", "page_journal:native_forced_eviction", "page_journal:forced_eviction", "page_journal:record_turnover"):
        rows = [row for row in result.stdout.splitlines() if f"`{provider}`" in row]
        assert len(rows) == 1
        assert "native execution is disabled" in rows[0]


def child_report(command: list[str], growth: bool | None = None) -> dict[str, Any]:
    provider = command[2]
    kernel = command[command.index("--kernel") + 1]
    packed_horizon = provider in ("horizon:decisions", "horizon:prepared_decisions")
    default = {"causal": "infer", "adaptive": "run", "branching": "decide",
               "horizon": "run_packed" if packed_horizon else "run"}.get(kernel, "replay")
    entries = [command[i + 1] for i, arg in enumerate(command) if arg == "--entry"] or [default]
    hosts = {
        "learning.acquisition:polynomial_graph_rows": ["pack_unary_examples"],
        "learning.acquisition:polynomial_graph_callbacks": ["read_numbers", "measure_vectors"],
        "learning.acquisition:polynomial_snapshots": ["read_numbers", "measure_vectors"],
        "learning.acquisition:prototype_fit": ["measure_vectors"],
        "learning.acquisition:centroid_fit": ["measure_vectors"],
        "learning.acquisition:scalar_fit": ["read_numbers"],
        "learning.acquisition:scalar_mixed": ["read_numbers"],
        "learning.acquisition:centered_projection": ["read_numbers", "measure_vectors"],
        "planning:changing_watching": ["encode_observations"],
        "horizon:decisions": ["pack_episode", "episode_size"],
        "residency:fresh": ["encode_compact"],
        "residency:labeled": ["encode_compact"],
        "planning:fresh_watching": ["discover_observations", "goal_values", "encode_observations"],
    }.get(provider, [])
    rates = [int(command[i + 1]) for i, arg in enumerate(command) if arg == "--calls-per-batch"]
    calls = dict(zip(entries, rates or [1] * len(entries), strict=True))
    calls.update(dict.fromkeys(hosts, 1))
    if provider == "learning.acquisition:scalar_fit":
        calls["read_numbers"] = 2
    entries.extend(hosts)
    return dict(provider=provider, kernel=kernel, entry=entries if len(entries) > 1 else entries[0],
                host_charged_entries=hosts, calls_per_batch=calls, within_growth_budget=growth,
                samples=[dict(native_steps_per_second=40.0, mean_batch_ms=1, process_ns=1_000_000_000, native_ns=800_000_000, steps=32,
                              crossings=32 * sum(calls.values()),
                              **{f"calls_{entry}": 32 * count for entry, count in calls.items()}) for _ in range(5)])


@pytest.mark.parametrize(("field", "value"), [
    ("provider", "planning:other"), ("kernel", "episodes"), ("entry", "solve"),
    ("calls_per_batch", {}), ("host_charged_entries", ["unexpected"]),
    ("process_ns", None), ("native_ns", 0), ("native_ns", 999999),
    ("calls_inverse_paths", None), ("calls_inverse_paths", 32.0), ("calls_unknown", 0),
    ("steps", 0), ("crossings", 0), ("crossings", 31), ("mean_batch_ms", float("nan")),
])
def test_suite_rejects_unverified_evidence(field: str, value: object, monkeypatch: pytest.MonkeyPatch) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    workloads = runpy.run_path(str(script))["workloads"]

    def run(command: list[str], **_: object) -> subprocess.CompletedProcess[str]:
        report = child_report(command)
        target = report if field in report else report["samples"][-1]
        if value is None:
            del target[field]
        else:
            target[field] = value
        return subprocess.CompletedProcess(command, 0, json.dumps(report), "")

    monkeypatch.setattr(subprocess, "run", run)
    assert workloads(["planning:installed_inverse"]) == 1


@pytest.mark.parametrize(("provider", "entry", "cases"), [
    ("learning.testing:acquiring_fitted", "acquire_packed", 16_384),
    ("learning.testing:acquiring_source_rows", "acquire_first", 16 * 4096),
    ("learning.testing:acquiring_packed_series", "acquire_packed", 8 * 16_384),
    ("learning.testing:streamed_certifying", "loss_tests", 4 * 16_384),
    ("learning.testing:sustained_evaluating", "score", 16_384),
    ("learning.inquiry:replaying_histories", "replayed_votes", 64 * 64),
    ("learning.inquiry:choosing_histories_narrow", "replayed_choices", 64 * 64),
    ("learning.inquiry:costing", "costs", 20),
    ("learning.inquiry:judging", "run", 400),
])
def test_fixed_case_evidence(provider: str, entry: str, cases: int) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    suite = runpy.run_path(str(script))
    kernel = next(kernel for _, listed, kernel, *_ in suite["WORKLOADS"] if listed == provider)
    args = [provider, "--kernel", kernel, "--entry", entry]
    plan = suite["_plan"](argparse.ArgumentParser(add_help=False), args)
    report = child_report([sys.executable, str(script), *args])
    for sample in report["samples"]:
        sample.update(steps=32 * cases, checked_batches=2)
    verify = suite["_verify_evidence"]
    verify(report, plan)
    last = report["samples"][-1]
    for key, value in (("steps", 32 * cases - 1), ("steps", 32 * cases + 1), ("checked_batches", 1)):
        original = last[key]
        last[key] = value
        with pytest.raises(ValueError, match="fixed case"):
            verify(report, plan)
        last[key] = original


@pytest.mark.parametrize("substitute", [False, True])
def test_suite_checks_each_native_count_even_when_the_total_matches(
        monkeypatch: pytest.MonkeyPatch, substitute: bool) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    workloads = runpy.run_path(str(script))["workloads"]

    def run(command: list[str], **_: object) -> subprocess.CompletedProcess[str]:
        report = child_report(command)
        if substitute:
            sample = report["samples"][-1]
            sample["calls_evict_text_summary"] -= 1
            sample["calls_append_bound_records"] += 1
        return subprocess.CompletedProcess(command, 0, json.dumps(report), "")

    monkeypatch.setattr(subprocess, "run", run)
    assert workloads(["page_journal:fixed_eviction"]) == int(substitute)


def test_failed_process_cannot_pass_with_complete_samples(monkeypatch: pytest.MonkeyPatch,
                                                            capsys: pytest.CaptureFixture[str]) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    workloads = runpy.run_path(str(script))["workloads"]

    def failed(command: list[str], **_: object) -> subprocess.CompletedProcess[str]:
        return subprocess.CompletedProcess(command, 1, json.dumps(child_report(command)), "cleanup failed")

    monkeypatch.setattr(subprocess, "run", failed)
    assert workloads(["planning:installed_inverse"]) == 1
    assert "cleanup failed" in capsys.readouterr().out


@pytest.mark.parametrize("extra", [
    ["--with", "episodes:infer_goals_into:1"],
    ["--with", "episodes:sample:1", "--with", "adaptive:sample:1"],
])
def test_entry_names_must_be_unique_across_kernels(extra: list[str]) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    plan = runpy.run_path(str(script))["_plan"]
    with pytest.raises(SystemExit) as error:
        plan(argparse.ArgumentParser(add_help=False), ["planning:batched", "--kernel", "planning", *extra])
    assert error.value.code == 2


@pytest.mark.parametrize(("batches", "calls", "valid"), [
    (16, 0, False), (16, 1, True), (32, 1, False), (32, 2, True), (32, 3, False),
    (17, 1, True), (17, 2, True), (17, 3, False), (15, 0, False),
])
def test_periodic_native_entry_counts(batches: int, calls: int, valid: bool) -> None:
    from fractions import Fraction

    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    measure = runpy.run_path(str(script))["measure"]

    class Clock:
        elapsed = 0

        def episode_elapsed(self) -> int:
            return self.elapsed

        def episode_calls(self, index: int) -> int:
            return (batches if index == 0 else calls) if self.elapsed > 1 else 0

    clock = Clock()

    def run() -> int:
        clock.elapsed += 1
        return 1

    arguments = (run, None, clock, batches, ["loss_test", "decision_cutoffs"], [1, Fraction(1, 16)])
    if valid:
        sample = measure(*arguments)
        assert sample["crossings"] == batches + calls
        assert sample["calls_loss_test"] == batches
        assert sample["calls_decision_cutoffs"] == calls
    else:
        with pytest.raises(RuntimeError, match="unexpected native call counts"):
            measure(*arguments)


@pytest.mark.parametrize(("growth", "code", "error", "passes"), [
    (None, 0, "", True), (True, 0, "", True), (False, 1, "", False), (False, 0, "", False), (True, 1, "", False),
    (None, -9, "", False), (None, 2, "failed", False), (None, 1, "cleanup failed at 100%", False),
])
def test_a_workload_passes_only_with_a_clean_exit_and_bounded_growth(
        monkeypatch: pytest.MonkeyPatch, growth: bool | None, code: int, error: str, passes: bool) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    workloads = runpy.run_path(str(script))["workloads"]

    def run(command: list[str], **_: object) -> subprocess.CompletedProcess[str]:
        return subprocess.CompletedProcess(command, code, json.dumps(child_report(command, growth)), error)

    monkeypatch.setattr(subprocess, "run", run)
    assert workloads(["residency:labeled"]) == int(not passes)


def test_the_speed_of_the_native_code_is_reported(monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    main = runpy.run_path(str(script))["main"]
    monkeypatch.setattr(sys, "argv", [str(script), "--workloads", "planning:installed_inverse"])
    monkeypatch.setattr(subprocess, "run", lambda command, **_: subprocess.CompletedProcess(
        command, 0, json.dumps(child_report(command)), ""))
    assert main() == 0
    assert capsys.readouterr().out.splitlines()[-1].endswith("| `planning:installed_inverse` | 40–40 | 1.000 ms | yes |")


def test_missing_or_inconsistent_clocks_are_refused() -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    check = runpy.run_path(str(script))["check_clocks"]
    whole = dict(steps=32, process_ns=100, native_ns=80, native_steps_per_second=4e8)
    check([whole])
    for samples in ([], [{}], [whole, whole | dict(native_ns=0)], [whole | dict(native_ns=101)], [whole | dict(process_ns=None)],
                    [whole | dict(native_steps_per_second=float("nan"))], [whole | dict(steps=33)]):
        with pytest.raises(ValueError):
            check(samples)


def test_an_incomplete_sample_set_fails(monkeypatch: pytest.MonkeyPatch) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    workloads = runpy.run_path(str(script))["workloads"]

    def child(command: list[str], **_: object) -> subprocess.CompletedProcess[str]:
        report = child_report(command)
        report["samples"] = report["samples"][:4]
        return subprocess.CompletedProcess(command, 0, json.dumps(report), "")

    monkeypatch.setattr(subprocess, "run", child)
    assert workloads(["planning:installed_inverse"]) == 1


@pytest.mark.parametrize(("provider", "expected"), [
    ("planning:changing_forecasts", ("encode_queries",)),
    ("planning:changing_watching", ("encode_observations",)),
    ("planning:fresh_watching", ("discover_observations", "goal_values", "encode_observations")),
    ("planning:changing_inverse", ("measure_paths", "encode_paths")),
    ("planning:inverse", ("install_paths", "discover_transitions", "inverse_features", "encode_paths")),
    ("learning.acquisition:scalar_fit", ("read_numbers",)),
    ("learning.acquisition:scalar_mixed", ("read_numbers",)),
    ("learning.acquisition:vector_fit", ("keep_vectors",)),
    ("forecasting:episodes", ("pack_episode",)),
    ("horizon:decisions", ("pack_episode", "episode_size")),
    ("residency:labeled", ("encode_compact",)),
    ("residency:fresh", ("encode_compact",)),
])
def test_host_boundary_calls_are_counted_without_native_credit(provider: str, expected: tuple[str, ...]) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    gate = runpy.run_path(str(script))
    kernel = "vectors" if provider.startswith("learning.acquisition:") else "episodes" if provider.startswith("learning.") else provider.split(":")[0]
    counts = gate["HOST_BOUNDARIES"][kernel, provider]
    twice = provider in ("learning.acquisition:scalar_fit", "learning.acquisition:vector_fit")
    assert counts == dict.fromkeys(expected, 2 if twice else 1)
    entries = tuple(counts)
    assert entries == expected
    wrapper = "#include <Python.h>\n" + "".join(
        f"extern int elisa_pymodule_{kernel}_{entry}(int);\n"
        f"int wrap_{entry}(int x) {{ return elisa_pymodule_{kernel}_{entry}(nested(x)); }}\n"
        for entry in entries
    )
    instrumented = gate["instrument"](wrapper, kernel, list(entries))
    assert "elapsed +=" not in instrumented
    for index, entry in enumerate(entries):
        assert f"return (++calls[{index}], elisa_pymodule_{kernel}_{entry}(nested(x)));" in instrumented
    profiled = gate["instrument"](wrapper, kernel, list(entries), profile_host=True)
    assert "elapsed +=" not in profiled
    for index, entry in enumerate(entries):
        assert profiled.count(f"elisa_pymodule_{kernel}_{entry}(nested(x))") == 1
        assert f"host_ns[{index}] += thread_ns() - host_start; ++calls[{index}]" in profiled
    with pytest.raises(RuntimeError, match="cannot identify one native invocation"):
        gate["instrument"](wrapper + wrapper, kernel, list(entries))


def test_inquiry_control_sizes_cover_the_whole_suite() -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    suite = runpy.run_path(str(script))
    inquiry = {provider for _, provider, *_ in suite["WORKLOADS"] if provider.startswith("learning.inquiry:")}
    sizes = suite["FIXED_STEPS_PER_BATCH"]
    assert inquiry == {provider for provider in sizes if provider.startswith("learning.inquiry:")}


def test_short_batch_cannot_be_compensated_by_a_larger_batch() -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    measure = runpy.run_path(str(script))["measure"]

    class Clock:
        def episode_elapsed(self) -> int:
            return 0

    sizes = iter((64, 63, 65, 64))
    with pytest.raises(ValueError, match="fixed case"):
        measure(lambda: next(sizes), None, Clock(), 2, [], [], expected=64)


def test_host_profile_excludes_checks_and_preserves_cpu_charge(monkeypatch: pytest.MonkeyPatch) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    measure = runpy.run_path(str(script))["measure"]

    class Clock:
        batches = 0

        def episode_elapsed(self) -> int:
            return self.batches * 60

        def episode_calls(self, index: int) -> int:
            return self.batches

        def episode_host_ns(self, index: int) -> int:
            assert index == 1
            return self.batches * 30

    clock = Clock()

    def run() -> int:
        clock.batches += 1
        return 1

    import time

    monkeypatch.setattr(time, "process_time_ns", lambda: clock.batches * 100)
    result = measure(run, lambda: None, clock, 3, ["infer", "pack"], [1, 1], profile_indices=range(1, 2))
    assert clock.batches == 5
    assert result["host_ns_pack"] == 90
    assert result["native_ns"] == 180
    assert result["native_steps_per_second"] == 3e9 / 180


def test_suite_keeps_raw_samples_even_for_failed_controls(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    workloads = runpy.run_path(str(script))["workloads"]
    reports = tmp_path / "reports"
    raw = json.dumps(dict(within_growth_budget=False, samples=[dict(mean_batch_ms=1)] * 5))
    child = subprocess.CompletedProcess(["python"], 1, raw, "diagnostic")
    monkeypatch.setattr(subprocess, "run", lambda *args, **kwargs: child)
    assert workloads(["planning:installed_inverse"], reports) == 1
    saved = json.loads((reports / "planning-installed_inverse.json").read_text())
    assert saved == dict(command=["python"], returncode=1, stdout=raw, stderr="diagnostic")
    with pytest.raises(FileExistsError):
        workloads(["planning:installed_inverse"], reports)


@pytest.mark.parametrize("completed", [0, 2, 5])
def test_timeout_keeps_completed_samples_without_passing(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch, completed: int) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    workloads = runpy.run_path(str(script))["workloads"]
    reports = tmp_path / "reports"
    samples = [{"mean_batch_ms": 0.125}] * completed

    def timeout(command: list[str], *, env: dict[str, str], timeout: int, **_: object) -> None:
        progress = Path(env["_NCA_CPU_PROGRESS"])
        if completed:
            progress.write_text(json.dumps(samples))
        progress.with_suffix(".tmp").write_text("[{")
        raise subprocess.TimeoutExpired(command, timeout, output=b"started", stderr=b"partial\xe2")

    monkeypatch.setattr(subprocess, "run", timeout)
    assert workloads(["planning:installed_inverse"], reports) == 1
    saved = json.loads((reports / "planning-installed_inverse.json").read_text())
    assert saved["command"][2] == "planning:installed_inverse"
    assert saved["returncode"] is None and saved["timeout_seconds"] == 280
    assert saved["partial_samples"] == samples
    assert saved["stdout"] == "started" and saved["stderr"] == "partial\ufffd"


def test_suite_reuses_emission_with_independent_entry_instrumentation(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    build = runpy.run_path(str(script))["build"]
    shared = tmp_path / "shared"
    shared.mkdir()
    monkeypatch.setenv("_NCA_CPU_SUITE_BUILD", str(shared))
    monkeypatch.setattr(native, "tools", lambda: (Path("elisac"), Path("runtime.o")))
    emissions = []

    def emit(directory: Path, kernel: str, source: Path, external: bool) -> None:
        emissions.append(kernel)
        (directory / "module.c").write_text(
            "#include <Python.h>\nelisa_pymodule_planning_solve();\nelisa_pymodule_planning_extract();\n")

    monkeypatch.setitem(build.__globals__, "_emit", emit)
    monkeypatch.setattr(subprocess, "run", lambda *args, **kwargs: None)
    for entry in ("solve", "extract"):
        directory = tmp_path / entry
        directory.mkdir()
        build(directory, "planning", [entry])
        wrapper = (directory / "module.c").read_text()
        assert wrapper.count("++calls[0]") == 1
        assert f"elisa_pymodule_planning_{entry}();\n    elapsed" in wrapper
    assert emissions == ["planning"]
    assert "++calls" not in (shared / "planning" / "module.c").read_text()


def test_branching_control_checks_every_supported_observation_and_value() -> None:
    from nca.planner.branching import Branch

    script = Path(__file__).resolve().parents[2] / "benchmarks" / "branching.py"
    check = runpy.run_path(str(script))["_check_policy"]
    leaf: Branch[int, int] = Branch(None, 1.)
    expected = Branch(0, 2., {1: leaf, 2: Branch(1, 3., {3: leaf})})
    assert check(Branch(0, 2., {2: expected.then[2], 1: leaf}), expected) == 4
    for children in ({}, {4: leaf}, {3: leaf, 4: leaf}):
        with pytest.raises(RuntimeError, match="observations"):
            check(Branch(0, 2., {1: leaf, 2: Branch(1, 3., children)}), expected)
    wrong: Branch[int, int]
    for wrong in (Branch(1, 1.), Branch(None, 1.01), Branch(None, float("nan"))):
        with pytest.raises(RuntimeError, match="action or value"):
            check(Branch(0, 2., {1: leaf, 2: Branch(1, 3., {3: wrong})}), expected)
