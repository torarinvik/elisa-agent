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


def test_inquiry_rebuilds_require_native_image_selection_and_replay() -> None:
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


def child_report(command: list[str], share: float, growth: bool | None = None) -> dict[str, Any]:
    provider = command[2]
    kernel = command[command.index("--kernel") + 1]
    budget = int(command[command.index("--cpu-budget") + 1])
    packed_horizon = provider in ("horizon:decisions", "horizon:prepared_decisions")
    default = {"causal": "infer", "adaptive": "run", "branching": "decide",
               "horizon": "run_packed" if packed_horizon else "run"}.get(kernel, "replay")
    entries = [command[i + 1] for i, arg in enumerate(command) if arg == "--entry"] or [default]
    hosts = {
        "learning.acquisition:polynomial_graph_rows": ["pack_unary_examples"],
        "learning.acquisition:polynomial_graph_callbacks": ["pack_feedback", "capture_regression_examples"],
        "learning.acquisition:polynomial_snapshots": ["pack_feedback", "capture_regression_examples"],
        "learning.acquisition:prototype_fit": ["pack_matrix"],
        "learning.acquisition:centroid_fit": ["pack_matrix"],
        "learning.acquisition:scalar_fit": ["pack_scalar_examples", "pack_feedback"],
        "learning.acquisition:scalar_feedback": ["pack_scalar_examples", "pack_feedback"],
        "learning.acquisition:scalar_replaced": ["pack_scalar_examples", "pack_feedback"],
        "learning.acquisition:scalar_interleaved": ["pack_scalar_examples", "pack_feedback"],
        "learning.acquisition:scalar_rotating": ["pack_scalar_examples"],
        "learning.acquisition:scalar_mixed": ["pack_feedback"],
        "learning.acquisition:centered_projection": ["pack_regression_examples"],
        "planning:changing_watching": ["encode_observations"],
        "horizon:decisions": ["pack_episode", "episode_size"],
        "residency:fresh": ["encode_compact"],
        "residency:labeled": ["encode_compact"],
        "planning:fresh_watching": ["discover_observations", "goal_values", "encode_observations"],
    }.get(provider, [])
    rates = [int(command[i + 1]) for i, arg in enumerate(command) if arg == "--calls-per-batch"]
    calls = dict(zip(entries, rates or [1] * len(entries), strict=True))
    calls.update(dict.fromkeys(hosts, 1))
    if provider in ("learning.acquisition:scalar_fit", "learning.acquisition:scalar_feedback",
                    "learning.acquisition:scalar_replaced",
                    "learning.acquisition:scalar_interleaved"):
        calls["pack_scalar_examples"] = 0
    entries.extend(hosts)
    outside_ns = round(share * 10_000_000)
    return dict(provider=provider, kernel=kernel, entry=entries if len(entries) > 1 else entries[0],
                host_charged_entries=hosts, calls_per_batch=calls, cpu_budget_percent=budget,
                within_budget=share <= budget, within_growth_budget=growth,
                within_10_percent=share <= 10, within_milestone=share <= 5, within_stretch=share <= 1,
                samples=[dict(outside_percent=100 * outside_ns / 1_000_000_000, mean_batch_ms=1,
                              process_ns=1_000_000_000, native_ns=1_000_000_000 - outside_ns, steps=32,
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
        report = child_report(command, 0.5)
        target = report if field in report else report["samples"][-1]
        if value is None:
            del target[field]
        else:
            target[field] = value
        return subprocess.CompletedProcess(command, 0, json.dumps(report), "")

    monkeypatch.setattr(subprocess, "run", run)
    assert workloads(["planning:installed_inverse"], 10) == 1


@pytest.mark.parametrize(("provider", "entry", "cases"), [
    ("learning.testing:acquiring_fitted", "acquire_fitted", 16_384),
    ("learning.testing:acquiring_source_rows", "acquire_source_rows", 16 * 4096),
    ("learning.testing:acquiring_packed_series", "acquire_packed_series", 8 * 16_384),
    ("learning.testing:streamed_certifying", "loss_tests", 4 * 16_384),
    ("learning.testing:sustained_evaluating", "score", 16_384),
    ("learning.inquiry:replaying_histories", "relevance_replay", 64 * 64),
    ("learning.inquiry:choosing_histories_narrow", "relevance_choices", 64 * 64),
    ("learning.inquiry:costing", "image_set_costs", 20),
    ("learning.inquiry:judging", "inquire", 400),
])
def test_fixed_case_evidence(provider: str, entry: str, cases: int) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    suite = runpy.run_path(str(script))
    args = [provider, "--kernel", "episodes", "--entry", entry]
    plan = suite["_plan"](argparse.ArgumentParser(add_help=False), args)
    report = child_report([sys.executable, str(script), *args, "--cpu-budget", "10"], 0.5)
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
        report = child_report(command, 0.5)
        if substitute:
            sample = report["samples"][-1]
            sample["calls_evict_text_summary"] -= 1
            sample["calls_append_bound_records"] += 1
        return subprocess.CompletedProcess(command, 0, json.dumps(report), "")

    monkeypatch.setattr(subprocess, "run", run)
    assert workloads(["page_journal:fixed_eviction"], 10) == int(substitute)


def test_failed_process_cannot_pass_with_compliant_samples(monkeypatch: pytest.MonkeyPatch,
                                                            capsys: pytest.CaptureFixture[str]) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    workloads = runpy.run_path(str(script))["workloads"]

    def failed(command: list[str], **_: object) -> subprocess.CompletedProcess[str]:
        return subprocess.CompletedProcess(command, 1, json.dumps(child_report(command, 0.5)), "cleanup failed")

    monkeypatch.setattr(subprocess, "run", failed)
    assert workloads(["planning:installed_inverse"]) == 1
    assert "cleanup failed" in capsys.readouterr().out


@pytest.mark.parametrize("extra", [
    ["--with", "episodes:solve:1"],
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


def test_every_other_form_names_a_native_control() -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    module = runpy.run_path(str(script))
    providers = {provider for _, provider, *_ in module["WORKLOADS"]}
    independent = {"page_journal:labeled", "page_journal:encoded", "learning.acquisition:vector_fit",
                   "learning.acquisition:packed_fit", "learning.acquisition:scalar_changing",
                   "forecasting:episodes", "forecasting:encoded_episodes",
                   "branching:decisions", "branching:encoded_decisions", "branching:policies",
                   "branching:retained_search", "branching:retained_pair", "branching:retained_medium", "branching:retained_wide",
                   "horizon:prepared_decisions"}
    conversions = module["CONVERSIONS"]
    assert set(conversions) == {
        "learning.acquisition:prototype_fit", "learning.acquisition:centroid_fit",
        "learning.acquisition:scalar_fit", "learning.acquisition:scalar_feedback",
        "learning.acquisition:scalar_replaced",
        "learning.acquisition:scalar_interleaved",
        "learning.acquisition:scalar_rotating",
        "learning.acquisition:scalar_mixed",
        "learning.acquisition:polynomial_graph_rows", "learning.acquisition:polynomial_graph_callbacks",
        "learning.acquisition:polynomial_snapshots", "learning.acquisition:centered_projection",
        "residency:fresh", "residency:labeled", "page_journal:mixed_records",
        "planning:fresh_watching", "planning:changing_watching", "planning:all_subsets",
        "planning:decoded_installation", "grounding.scopes:batched",
        "adaptive:visits", "causal:queries", "causal:learning",
        "horizon:decisions", "branching:stochastic_policies",
    }
    independent.update(conversions)
    independent.update(conversions.values())
    assert independent <= providers
    assert independent.isdisjoint(module["FORMS"])
    for provider, (kind, bound) in module["FORMS"].items():
        assert kind in ("reference", "single step", "setup")
        assert provider in providers and bound in providers
        assert bound not in module["FORMS"]


@pytest.mark.parametrize(("selector", "single", "batch", "kernel", "entry"), [
    ("residency:fresh", "residency:fresh", "residency:points", "residency", "replay_points"),
    ("causal:graph_search", "causal:graph_search", "causal:graph_installation", "causal", "generate_learner"),
    ("causal:learning", "causal:learning", "causal:encoded_posterior", "causal", "learn_structures"),
    ("planning:fresh_watching", "planning:fresh_watching", "planning:reachable_watching", "goal_model", "reachable"),
    ("competing producers, one request", "planning:competing", "planning:competing_batch", "planning", "ordered_solve"),
])
def test_comparison_requires_matching_native_operation(
        selector: str, single: str, batch: str, kernel: str, entry: str, monkeypatch: pytest.MonkeyPatch) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    workloads = runpy.run_path(str(script))["workloads"]
    calls = []

    def run(command: list[str], **_: object) -> subprocess.CompletedProcess[str]:
        calls.append(command[2:])
        share = 11.0 if command[2] == batch else 0.5
        report = json.dumps(child_report(command, share))
        return subprocess.CompletedProcess(command, int(share > 10), report, "")

    monkeypatch.setattr(subprocess, "run", run)
    assert workloads([selector], 10) == 1
    assert [call[0] for call in calls] == [single, batch]
    assert calls[1][calls[1].index("--kernel") + 1] == kernel
    assert calls[1][calls[1].index("--entry") + 1] == entry


@pytest.mark.parametrize("conversion_share", [0.5, 10.0, 10.000001])
@pytest.mark.parametrize("packed_share", [0.5, 10.000001])
def test_packed_control_carries_the_budget_of_its_object_form(
        conversion_share: float, packed_share: float, monkeypatch: pytest.MonkeyPatch,
        capsys: pytest.CaptureFixture[str]) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    module = runpy.run_path(str(script))
    monkeypatch.setenv("NCA_BENCH_FP64_ROWS", "unused")
    for conversion, packed in module["CONVERSIONS"].items():
        shares = {conversion: conversion_share, packed: packed_share}
        calls: list[str] = []

        def run(command: list[str], **_: object) -> subprocess.CompletedProcess[str]:
            calls.append(command[2])
            share = shares[command[2]]
            report = json.dumps(child_report(command, share))
            return subprocess.CompletedProcess(command, int(share > 10), report, "")

        monkeypatch.setattr(subprocess, "run", run)
        assert module["workloads"]([conversion], 10) == int(packed_share > 10)
        assert calls == [conversion, packed]
        object_row, packed_row = capsys.readouterr().out.splitlines()[-2:]
        assert f"`{conversion}`" in object_row and f"{conversion_share:.2f}" in object_row
        assert object_row.endswith(f" object form of `{packed}`{'' if packed_share <= 10 else ', which does not comply'} |")
        assert f"`{packed}`" in packed_row
        assert packed_row.endswith(" yes |" if packed_share <= 10 else " no |")


@pytest.mark.parametrize(("share", "growth", "code", "error"), [
    (60, False, 1, ""), (60, None, -9, ""), (60, None, 2, "failed"),
    (0.5, None, 1, "cleanup failed at 100%"),
])
def test_bound_native_success_cannot_hide_control_failure(
        monkeypatch: pytest.MonkeyPatch, share: float, growth: bool | None, code: int, error: str) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    workloads = runpy.run_path(str(script))["workloads"]

    def run(command: list[str], **_: object) -> subprocess.CompletedProcess[str]:
        labeled = command[2] == "residency:labeled"
        peak = share if labeled else 0.5
        report = child_report(command, peak, growth if labeled else None)
        return subprocess.CompletedProcess(command, code if labeled else 0, json.dumps(report), error if labeled else "")

    monkeypatch.setattr(subprocess, "run", run)
    assert workloads(["residency:labeled"], 10) == 1


@pytest.mark.parametrize(("peak", "milestone", "stretch"), [
    (9.999999, False, False), (10.0, False, False), (10.000001, False, False),
    (1.0, True, True), (1.000001, True, False), (5.0, True, False), (5.000001, False, False),
])
def test_cpu_ceilings_apply_to_each_unrounded_sample(peak: float, milestone: bool, stretch: bool) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    status = runpy.run_path(str(script))["cpu_status"]
    samples = [dict(outside_percent=share, process_ns=100_000_000, native_ns=100_000_000 - round(share * 1_000_000))
               for share in (0.1, peak, 0.2)]
    for budget, expected in ((1, stretch), (5, milestone), (10, peak <= 10)):
        assert status(samples, budget) == dict(cpu_budget_percent=budget, within_budget=expected,
                                               within_10_percent=peak <= 10,
                                               within_milestone=milestone, within_stretch=stretch)


@pytest.mark.parametrize("budget", [1, 5, 10])
def test_clock_ratios_decide_even_if_displayed_percentages_coincide(budget: int) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    status = runpy.run_path(str(script))["cpu_status"]
    total = 10**19
    for delta in (-1, 0, 1):
        outside = total * budget // 100 + delta
        sample = dict(process_ns=total, native_ns=total - outside, outside_percent=100 * outside / total)
        assert sample["outside_percent"] == budget
        assert status([sample], budget)["within_budget"] is (delta <= 0)


def test_cpu_budget_rejects_missing_or_invalid_measurements() -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    status = runpy.run_path(str(script))["cpu_status"]
    for samples in ([], [{"outside_percent": -1}], [{"outside_percent": 1}],
                    [{"outside_percent": 1, "process_ns": 100, "native_ns": 99}, {"outside_percent": float("nan")}],
                    [{"outside_percent": 1, "process_ns": 100, "native_ns": 80}]):
        with pytest.raises(ValueError):
            status(samples, 5)
    assert controls("--cpu-budget", "6", "planning").returncode == 2


@pytest.mark.parametrize(("options", "budget", "growth_ok", "expected"), [
    (["--cpu-budget", "10"], 10, True, 0),
    ([], 1, True, 1), (["--cpu-budget", "5"], 5, True, 0), (["--cpu-budget", "5"], 5, False, 1),
])
def test_workload_budget_reaches_child_and_preserves_growth_check(
        monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], options: list[str],
        budget: int, growth_ok: bool, expected: int) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    main = runpy.run_path(str(script))["main"]
    monkeypatch.setattr(sys, "argv", [str(script), "--workloads", "planning:installed_inverse", *options])

    def run(command: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        assert command[command.index("--cpu-budget") + 1] == str(budget)
        report = child_report(command, 2.0, growth_ok)
        return subprocess.CompletedProcess(command, expected, json.dumps(report), "")

    monkeypatch.setattr(subprocess, "run", run)
    assert main() == expected
    output = capsys.readouterr().out
    assert f"CPU budget {budget}%" in output
    assert f"| yes | no | {'yes' if expected == 0 else 'no'} |" in output


@pytest.mark.parametrize("field", ["within_10_percent", "within_milestone", "within_stretch"])
def test_workload_rejects_inconsistent_secondary_thresholds(monkeypatch: pytest.MonkeyPatch, field: str) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    workloads = runpy.run_path(str(script))["workloads"]

    def child(command: list[str], **_: object) -> subprocess.CompletedProcess[str]:
        report = child_report(command, 0.5)
        report[field] = False
        return subprocess.CompletedProcess(command, 0, json.dumps(report), "")

    monkeypatch.setattr(subprocess, "run", child)
    assert workloads(["planning:installed_inverse"], 10) == 1


@pytest.mark.parametrize(("count", "budget", "exit_code"), [(4, 5, 0), (5, 1, 0), (5, 5, 1)])
def test_milestone_fails_closed_on_incomplete_or_failed_child(
        monkeypatch: pytest.MonkeyPatch, count: int, budget: int, exit_code: int) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    workloads = runpy.run_path(str(script))["workloads"]

    def child(command: list[str], **_: object) -> subprocess.CompletedProcess[str]:
        report = child_report(command, 0.5)
        report["cpu_budget_percent"] = budget
        report["samples"] = report["samples"][:count]
        return subprocess.CompletedProcess(command, exit_code, json.dumps(report), "")

    monkeypatch.setattr(subprocess, "run", child)
    assert workloads(["planning:installed_inverse"], 5) == 1


@pytest.mark.parametrize(("provider", "expected"), [
    ("planning:mapped_risk", ("pack_risk_rates",)),
    ("planning:changing_forecasts", ("encode_queries",)),
    ("planning:changing_watching", ("encode_observations",)),
    ("planning:fresh_watching", ("discover_observations", "goal_values", "encode_observations")),
    ("planning:changing_inverse", ("measure_paths", "encode_paths")),
    ("planning:inverse", ("install_paths", "discover_transitions", "inverse_features", "encode_paths")),
    ("learning.acquisition:scalar_fit", ("pack_scalar_examples", "pack_feedback")),
    ("learning.acquisition:scalar_feedback", ("pack_scalar_examples", "pack_feedback")),
    ("learning.acquisition:scalar_replaced", ("pack_scalar_examples", "pack_feedback")),
    ("learning.acquisition:scalar_interleaved", ("pack_scalar_examples", "pack_feedback")),
    ("learning.acquisition:scalar_rotating", ("pack_scalar_examples",)),
    ("learning.acquisition:scalar_mixed", ("pack_feedback",)),
    ("learning.inquiry:replaying", ("pack_judgements",)),
    ("learning.inquiry:replaying_narrow", ("pack_judgements",)),
    ("learning.inquiry:replay_choice", ("pack_judgements",)),
    ("learning.inquiry:appending", ("pack_judgements",)),
    ("learning.inquiry:appending_typed", ("stage_typed_judgements",)),
    ("forecasting:episodes", ("pack_episode",)),
    ("horizon:decisions", ("pack_episode", "episode_size")),
    ("residency:labeled", ("encode_compact",)),
    ("residency:fresh", ("encode_compact",)),
])
def test_host_boundary_calls_are_counted_without_native_credit(provider: str, expected: tuple[str, ...]) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    gate = runpy.run_path(str(script))
    kernel = "episodes" if provider.startswith("learning.") else provider.split(":")[0]
    counts = gate["HOST_BOUNDARIES"][kernel, provider]
    if provider in ("learning.acquisition:scalar_fit", "learning.acquisition:scalar_feedback",
                    "learning.acquisition:scalar_replaced",
                    "learning.acquisition:scalar_interleaved"):
        assert counts == {"pack_scalar_examples": 0, "pack_feedback": 1}
    else:
        assert counts == dict.fromkeys(expected, 2 if provider.startswith("learning.inquiry:appending") else 1)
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
    assert sizes["learning.inquiry:replaying_fresh_label_windows"] == 64 * 512
    online = "learning.inquiry:replaying_retained_packed_batches"
    assert suite["FORMS"]["learning.inquiry:replaying_retained_indexed_batches"] == ("single step", online)
    assert online not in suite["FORMS"]
    assert sizes[online] == 64 * 512
    arguments = next(args for _, provider, _, args, _ in suite["WORKLOADS"] if provider == online)
    assert arguments == ("--entry", "step_retained_inquiry", "--calls-per-batch", "64",
                         "--entry", "close_indexed_inquiry", "--calls-per-batch", "1")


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
    assert result["outside_percent"] == 40


def test_suite_keeps_raw_samples_even_for_failed_controls(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    workloads = runpy.run_path(str(script))["workloads"]
    reports = tmp_path / "reports"
    raw = json.dumps(dict(cpu_budget_percent=5, within_budget=False, within_growth_budget=None,
                          samples=[dict(outside_percent=5.001, mean_batch_ms=1)] * 5))
    child = subprocess.CompletedProcess(["python"], 1, raw, "diagnostic")
    monkeypatch.setattr(subprocess, "run", lambda *args, **kwargs: child)
    assert workloads(["planning:installed_inverse"], 5, reports) == 1
    saved = json.loads((reports / "planning-installed_inverse.json").read_text())
    assert saved == dict(command=["python"], returncode=1, stdout=raw, stderr="diagnostic")
    with pytest.raises(FileExistsError):
        workloads(["planning:installed_inverse"], 5, reports)


@pytest.mark.parametrize("completed", [0, 2, 5])
def test_timeout_keeps_completed_samples_without_passing(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch, completed: int) -> None:
    script = Path(__file__).resolve().parents[2] / "benchmarks" / "episode_cpu.py"
    workloads = runpy.run_path(str(script))["workloads"]
    reports = tmp_path / "reports"
    samples = [{"outside_percent": 0.125}] * completed

    def timeout(command: list[str], *, env: dict[str, str], timeout: int, **_: object) -> None:
        progress = Path(env["_NCA_CPU_PROGRESS"])
        if completed:
            progress.write_text(json.dumps(samples))
        progress.with_suffix(".tmp").write_text("[{")
        raise subprocess.TimeoutExpired(command, timeout, output=b"started", stderr=b"partial\xe2")

    monkeypatch.setattr(subprocess, "run", timeout)
    assert workloads(["planning:installed_inverse"], 10, reports) == 1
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
    monkeypatch.setenv("ELISA_RUNTIME_OBJ", "runtime.o")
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
