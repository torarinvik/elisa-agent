"""Check the sustained CPU budget of a trusted synchronous native workload.

A provider named module:factory configures the session once. Its returned
callable must do all recurring preparation, execution and result handling and
return the number of steps processed. Each invocation must call each selected
native entry point the declared number of times (default one). A workload that
calls several kernels names the others' entries with ``--with``; an unnamed
kernel's time counts as outside Elisa. This gate covers CPU-only workloads.

A provider may instead return its run and a check apart. The check compares
the latest batch's results with a reference; that is verification, not part of
the workload. The gate then checks one batch before and one after each timed
sample, outside the timed batches, and reports the check's CPU separately.

Samples measure the sustained state. Before the first sample the gate runs
WARMUP_BATCHES untimed batches, so interpreter specialization and the
session's first-use caches do not fall in it; the memory growth it reports
includes those batches. A provider with finite inputs must supply them too.
"""

from __future__ import annotations

import argparse
import ctypes
import importlib
import json
import math
import os
import resource
import subprocess
import sys
import sysconfig
import tempfile
import time
import tracemalloc
from fractions import Fraction
from collections.abc import Callable
from pathlib import Path
from typing import Any, NamedTuple

from nca import native

# Python's adaptive interpreter and first-use caches settle within about a
# hundred calls of a workload; the guarded graph catalog was the slowest.
WARMUP_BATCHES = 128

# Count only the actual Elisa call as native. Argument conversion, result
# construction, instrumentation and Python libraries all consume the allowance.
# The call is timed by the calling thread's CPU clock: it is finer and cheaper
# to read than the process clock, and CPU any thread started by a kernel spends
# counts in the process total but not as native, so the share stays an upper
# bound.
CLOCK = """
#include <stdint.h>
#include <time.h>
static uint64_t elapsed, calls[ENTRY_COUNT], host_ns[ENTRY_COUNT];
static uint64_t thread_ns(void) {
    struct timespec value;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &value)) abort();
    return (uint64_t)value.tv_sec * 1000000000ULL + value.tv_nsec;
}
uint64_t episode_elapsed(void) { return elapsed; }
uint64_t episode_host_ns(unsigned index) { return host_ns[index]; }
uint64_t episode_calls(unsigned index) { return calls[index]; }
"""


# These entries can run Python callbacks and convert Python objects. Count
# their crossings while charging their entire CPU cost to the host.
PLANNING_BOUNDARIES = {
    "planning:mapped_risk": ("pack_risk_rates",),
    "planning:changing_forecasts": ("encode_queries",),
    "planning:changing_watching": ("encode_observations",),
    "planning:fresh_watching": ("discover_observations", "goal_values", "encode_observations"),
    "planning:changing_inverse": ("measure_paths", "encode_paths"),
    "planning:inverse": ("install_paths", "discover_transitions", "inverse_features", "encode_paths"),
}
HOST_BOUNDARIES = {
    ("planning", provider): dict.fromkeys(entries, 1) for provider, entries in PLANNING_BOUNDARIES.items()
}
for provider in ("replaying", "replaying_narrow", "replay_choice", "appending"):
    HOST_BOUNDARIES["episodes", f"learning.inquiry:{provider}"] = {"pack_judgements": 2 if provider == "appending" else 1}
HOST_BOUNDARIES["episodes", "learning.inquiry:appending_typed"] = {"stage_typed_judgements": 2}
for provider in ("prototype_fit", "centroid_fit"):
    HOST_BOUNDARIES["prototypes", f"learning.acquisition:{provider}"] = {"pack_matrix": 1}
HOST_BOUNDARIES["episodes", "learning.acquisition:scalar_fit"] = {"pack_scalar_examples": 0, "pack_feedback": 1}
HOST_BOUNDARIES["episodes", "learning.acquisition:scalar_feedback"] = {"pack_scalar_examples": 0, "pack_feedback": 1}
HOST_BOUNDARIES["episodes", "learning.acquisition:scalar_replaced"] = {"pack_scalar_examples": 0, "pack_feedback": 1}
HOST_BOUNDARIES["episodes", "learning.acquisition:scalar_interleaved"] = {"pack_scalar_examples": 0, "pack_feedback": 1}
HOST_BOUNDARIES["episodes", "learning.acquisition:scalar_rotating"] = {"pack_scalar_examples": 1}
HOST_BOUNDARIES["episodes", "learning.acquisition:scalar_mixed"] = {"pack_feedback": 1}
HOST_BOUNDARIES["episodes", "learning.acquisition:vector_fit"] = {"pack_affine_examples": 1}
HOST_BOUNDARIES["episodes", "learning.acquisition:centered_projection"] = {"pack_regression_examples": 1}
HOST_BOUNDARIES["episodes", "learning.acquisition:polynomial_graph_rows"] = {"pack_unary_examples": 1}
HOST_BOUNDARIES["episodes", "learning.acquisition:polynomial_graph_callbacks"] = {
    "pack_feedback": 1, "capture_regression_examples": 1,
}
HOST_BOUNDARIES["episodes", "learning.acquisition:polynomial_snapshots"] = {
    "pack_feedback": 1, "capture_regression_examples": 1,
}
for provider in ("labeled", "fresh"):
    HOST_BOUNDARIES["residency", f"residency:{provider}"] = {"encode_compact": 1}
HOST_BOUNDARIES["forecasting", "forecasting:episodes"] = {"pack_episode": 1}
HOST_BOUNDARIES["horizon", "horizon:decisions"] = {"pack_episode": 1, "episode_size": 1}
BOUNDARY_ENTRIES = frozenset((kernel, entry) for (kernel, _), counts in HOST_BOUNDARIES.items() for entry in counts)


def instrument_call(source: str, call: str, counted: str, *, boundary: bool, profile_index: int | None = None) -> str | None:
    """Count an invocation at its evaluation site and optionally time it."""
    starts = [at for at in range(len(source)) if source.startswith(call, at)
              and not source[source.rindex("\n", 0, at) + 1:at].startswith("extern")]
    if len(starts) != 1:
        return None
    start, depth = starts[0], 0
    for end in range(start + len(call) - 1, len(source)):
        depth += (source[end] == "(") - (source[end] == ")")
        if depth == 0:
            break
    else:
        return None
    line = source.rindex("\n", 0, start) + 1
    invocation = source[start:end + 1]
    if profile_index is not None:
        # Keep the call at its evaluation site, including inside a conditional.
        # These bindings return a scalar result or a status code.
        timed = (f"__extension__({{ uint64_t host_start = thread_ns(); "
                 f"__auto_type host_value = {invocation}; "
                 f"host_ns[{profile_index}] += thread_ns() - host_start; {counted}; host_value; }})")
        return source[:start] + timed + source[end + 1:]
    if boundary:
        return source[:start] + f"({counted}, {invocation})" + source[end + 1:]
    if not source[line:start].strip() and source[end + 1:].startswith(";"):
        # A call that is its own statement, as of a void entry, has no value to keep.
        return (source[:line] + "    uint64_t started = thread_ns();\n" + source[line:end + 2] + counted
                + source[end + 2:])
    return (source[:line] + f"    uint64_t started = thread_ns();\n    __typeof__({invocation}) native_value = {invocation};"
            + counted + "\n" + source[line:start] + "native_value" + source[end + 1:])


def instrument(source: str, kernel: str, entries: list[str], *, profile_host: bool = False) -> str:
    for index, entry in enumerate(entries):
        marker = f"int32_t native_status = elisa_pymodule_{kernel}_{entry}("
        boundary = (kernel, entry) in BOUNDARY_ENTRIES
        counted = f"++calls[{index}]" if boundary else f"\n    elapsed += thread_ns() - started; ++calls[{index}];"
        if boundary or source.count(marker) != 1:
            valued = instrument_call(source, f"elisa_pymodule_{kernel}_{entry}(", counted, boundary=boundary,
                                     profile_index=index if boundary and profile_host else None)
            if valued is None:
                raise RuntimeError(f"cannot identify one native invocation for {entry}")
            source = valued
            continue
        start = source.index(marker)
        end = source.index(";", start) + 1
        source = source[:start] + "uint64_t started = thread_ns();\n    " + source[start:end] + counted + source[end:]
    clock = CLOCK.replace("ENTRY_COUNT", str(len(entries)))
    return source.replace("#include <Python.h>", "#include <Python.h>\n" + clock, 1)


def localize_collections(obj: Path, runtime: Path) -> None:
    """Match pymodule-so when a kernel includes standard library definitions."""
    def symbols(path: Path) -> set[str]:
        output = subprocess.check_output([os.getenv("ELISA_LLVM_NM", "llvm-nm"), "-g",
                                          "--defined-only", "--just-symbol-name", path],
                                         text=True, timeout=10)
        return set(output.splitlines())

    shared = symbols(obj) & symbols(runtime)
    if any(name.lstrip("_").startswith("elisa_collection_") for name in shared):
        raise RuntimeError("rebuild Stage1 with shared runtime collection state")
    if shared:
        names = obj.with_suffix(".symbols")
        names.write_text("".join(name + "\n" for name in sorted(shared)))
        subprocess.run([os.getenv("ELISA_LLVM_OBJCOPY", "llvm-objcopy"),
                        f"--localize-symbols={names}", obj], check=True, timeout=10)


def _emit(directory: Path, kernel: str, source: Path, external: bool) -> None:
    compiler = os.environ["ELISA_STAGE1"]
    runtime = os.environ["ELISA_RUNTIME_OBJ"]
    obj, wrapper = directory / (kernel + ".o"), directory / "module.c"
    # pymodule-so defaults to optimized PIC. Plain object emission defaults
    # to O0, which inflates the native denominator and hides boundary costs.
    environment = dict(os.environ, ELISA_STAGE1_PIC="1")
    for mode, target in [("obj", obj), ("pymodule-c", wrapper)]:
        subprocess.run([compiler, "-O2", *native.compile_flags(), "-emit", mode,
                        "-o", target, source], env=environment, check=True, timeout=120 if external or kernel in ("planning", "indexed_pages", "working_memory", "episodes") else 25)
    if external or kernel in ("planning", "page_journal"):
        localize_collections(obj, Path(runtime))


def build(directory: Path, kernel: str, entries: list[str], *, source: Path | None = None,
          libraries: tuple[str, ...] = (), profile_host: bool = False) -> Path:
    """Use the ordinary emitter with a timed wrapper in an isolated directory."""
    runtime = os.environ["ELISA_RUNTIME_OBJ"]
    external = source is not None
    source = source or Path(native.__file__).with_name(kernel + ".elisa")
    # A suite has a private directory and runs its children sequentially.
    # Publish only complete compiler output. Instrumentation is per workload.
    shared = os.getenv("_NCA_CPU_SUITE_BUILD")
    if shared and (not external or source == Path(__file__).with_name("goal_model.elisa")):
        emitted = Path(shared) / kernel
        if not emitted.exists():
            with tempfile.TemporaryDirectory(dir=shared) as staging:
                _emit(Path(staging), kernel, source, external)
                Path(staging).rename(emitted)
    else:
        emitted = directory
        _emit(emitted, kernel, source, external)
    obj = emitted / (kernel + ".o")
    wrapper = directory / "module.c"
    wrapper.write_text(instrument((emitted / "module.c").read_text(), kernel, entries, profile_host=profile_host))
    library = directory / (kernel + sysconfig.get_config_var("EXT_SUFFIX"))
    flags = ["-bundle", "-undefined", "dynamic_lookup"] if sys.platform == "darwin" else ["-shared"]
    subprocess.run(["cc", "-O2", "-fPIC", *flags, "-I", sysconfig.get_path("include"),
                    wrapper, obj, runtime, *native.link_flags(source), *libraries, "-ldl", "-lm", "-o", library],
                   check=True, timeout=20)
    return library


class Clocks:
    """The timed entries of several instrumented kernels, read as one."""

    def __init__(self, libraries: list[tuple[Path, int]]) -> None:
        self._parts: list[tuple[Any, int]] = []
        for library, entries in libraries:
            clock = ctypes.CDLL(str(library))
            clock.episode_host_ns.restype = clock.episode_elapsed.restype = clock.episode_calls.restype = ctypes.c_uint64
            self._parts.extend((clock, index) for index in range(entries))
        self._clocks = list({id(clock): clock for clock, _ in self._parts}.values())

    def episode_elapsed(self) -> int:
        return sum(clock.episode_elapsed() for clock in self._clocks)

    def episode_host_ns(self, index: int) -> int:
        clock, own = self._parts[index]
        return int(clock.episode_host_ns(own))

    def episode_calls(self, index: int) -> int:
        clock, own = self._parts[index]
        return int(clock.episode_calls(own))


def instrumented(work: Path, kernel: str, entries: list[str], *, profile_host: bool = False) -> Path:
    """Build one kernel with timed entries and make the workload load that build."""
    work.mkdir(exist_ok=True)
    source = Path(__file__).with_name("goal_model.elisa") if kernel == "goal_model" else None
    library = build(work, kernel, entries, source=source, profile_host=profile_host)
    native.__path__.insert(0, str(work))
    extension = native.load(kernel)
    if extension is None or Path(extension.__file__ or "").resolve() != library.resolve():
        raise RuntimeError("workload is not using the instrumented module")
    return library


def _validate_steps(size: int, expected: int | None) -> None:
    if type(size) is not int or size <= 0:
        raise ValueError("workload must process a positive number of steps")
    if expected is not None and size != expected:
        raise ValueError(f"fixed case count differs from control: expected {expected}, got {size}")


def checked(run: Callable[[], int], check: Callable[[], None] | None, expected: int | None = None) -> int:
    """Run one batch and check it, returning the CPU nanoseconds the check took."""
    _validate_steps(run(), expected)
    if check is None:
        return 0
    started = time.process_time_ns()
    check()
    return time.process_time_ns() - started


def _valid_count(count: int, batches: int, rate: int | Fraction) -> bool:
    # Only a partial period permits rounding. Warmup-only entries must stay idle.
    expected = batches * rate
    return type(count) is int and (rate == 0 or count > 0) and math.floor(expected) <= count <= math.ceil(expected)


def measure(run: Callable[[], int], check: Callable[[], None] | None, clock: Any, batches: int,
            entries: list[str], calls_per_batch: list[int | Fraction], *,
            profile_indices: range = range(0), expected: int | None = None) -> dict[str, int | float]:
    checking = checked(run, check, expected)
    host = {i: clock.episode_host_ns(i) for i in profile_indices}
    before = clock.episode_elapsed()
    calls = [clock.episode_calls(i) for i in range(len(entries))]
    start = time.perf_counter_ns()
    cpu = time.process_time_ns()
    steps = 0
    for _ in range(batches):
        size = run()
        _validate_steps(size, expected)
        steps += size
    total = time.process_time_ns() - cpu
    wall = time.perf_counter_ns() - start
    inside = clock.episode_elapsed() - before
    counts = {name: clock.episode_calls(i) - calls[i] for i, name in enumerate(entries)}
    if not all(_valid_count(count, batches, rate)
               for count, rate in zip(counts.values(), calls_per_batch, strict=True)):
        raise RuntimeError(f"unexpected native call counts {counts}")
    if not 0 < inside <= total:
        raise RuntimeError("missing or inconsistent native measurements")
    breakdown = {f"host_ns_{entries[i]}": clock.episode_host_ns(i) - start_ns for i, start_ns in host.items()}
    checking += checked(run, check, expected)
    breakdown.update({f"calls_{name}": count for name, count in counts.items()})
    return dict(**breakdown, steps=steps, crossings=sum(counts.values()), process_ns=total, native_ns=inside,
                outside_percent=100 * (total - inside) / total,
                steps_per_second=steps * 1e9 / wall, mean_batch_ms=wall / batches / 1e6,
                checked_batches=0 if check is None else 2, check_ns_per_batch=checking // 2)


# The representative sustained control of each workload: its name, provider, kernel, further
# arguments, and the test libraries (tests/native) it reads from the environment.
INDEXED_INQUIRY_ENTRIES = (
    "--entry", "stage_indexed_judgements", "--entry", "relevance_projected_replay",
    "--calls-per-batch", "2", "--calls-per-batch", "2",
)

# An object-based call converts its Python arguments on every invocation, so
# its share measures that conversion. Its packed counterpart is the recurring
# form of the same computation and carries the sustained CPU requirement.
# Selecting the object-based call measures and reports both.
CONVERSIONS = {
    "learning.acquisition:prototype_fit": "learning.acquisition:prototype_packed",
    "learning.acquisition:centroid_fit": "learning.acquisition:centroid_packed",
    "learning.acquisition:scalar_fit": "learning.acquisition:scalar_packed",
    "learning.acquisition:scalar_feedback": "learning.acquisition:scalar_packed",
    "learning.acquisition:scalar_replaced": "learning.acquisition:scalar_packed",
    "learning.acquisition:scalar_interleaved": "learning.acquisition:scalar_packed",
    "learning.acquisition:scalar_rotating": "learning.acquisition:scalar_packed",
    "learning.acquisition:scalar_mixed": "learning.acquisition:scalar_packed",
    "learning.acquisition:polynomial_snapshots": "learning.acquisition:polynomial_packed",
    "learning.acquisition:polynomial_graph_rows": "learning.acquisition:polynomial_graph",
    "learning.acquisition:polynomial_graph_callbacks": "learning.acquisition:polynomial_graph",
    "residency:fresh": "residency:points",
    "residency:labeled": "residency:encoded",
    "page_journal:mixed_records": "page_journal:mixed_payloads",
    "planning:fresh_watching": "planning:reachable_watching",
    "planning:changing_watching": "planning:labeled_watching",
    "planning:all_subsets": "planning:bound_subsets",
    "adaptive:visits": "adaptive:encoded_visits",
    "learning.acquisition:centered_projection": "learning.acquisition:packed_projection",
    "causal:queries": "causal:encoded_queries",
    "causal:learning": "causal:encoded_posterior",
    "horizon:decisions": "horizon:encoded_decisions",
    "branching:stochastic_policies": "branching:retained_search",
}

# Besides the object forms in CONVERSIONS, only independent references,
# interactive steps and one-time installation can use a corresponding native
# workload for the sustained CPU requirement.
FORMS: dict[str, tuple[str, str]] = {
    "retained_replay:composed_reference": ("reference", "retained_replay:composed"),
    "learning.acquisition:polynomial_graph_reference": ("reference", "learning.acquisition:polynomial_graph"),
    "planning:binding_installation": ("single step", "planning:batched_installation"),
    "planning:single": ("single step", "planning:batched"),
    "planning:changing_sources": ("single step", "planning:source_batch"),
    "planning:competing": ("single step", "planning:competing_batch"),
    "planning:repeated_arguments": ("single step", "planning:batched_arguments"),
    "planning:packed_arguments": ("single step", "planning:batched_arguments"),
    "planning:changing_inputs": ("single step", "planning:bound_subsets"),
    "planning:bound_eight": ("single step", "planning:bound_subsets"),
    "planning:stream_eight": ("single step", "planning:stream_subsets"),
    "page_journal:record_turnover_scalar": ("single step", "page_journal:record_turnover"),
    "causal:graph_search": ("setup", "causal:graph_installation"),
    "learning.inquiry:appending": ("single step", "learning.inquiry:replaying_retained_indexed_windows"),
    "learning.inquiry:appending_typed": ("single step", "learning.inquiry:replaying_retained_indexed_windows"),
    "learning.inquiry:appending_indexed": ("single step", "learning.inquiry:replaying_retained_indexed_windows"),
    "learning.inquiry:appending_and_voting_indexed": ("single step", "learning.inquiry:replaying_retained_indexed_windows"),
    "learning.inquiry:replaying_retained_indexed_batches": ("single step", "learning.inquiry:replaying_retained_packed_batches"),
    "learning.inquiry:replaying_indexed_schedule": ("single step", "learning.inquiry:replaying_sustained_indexed_schedule"),
    "learning.inquiry:rebuilding": ("single step", "learning.inquiry:judging"),
    "learning.inquiry:rebuilding_long": ("single step", "learning.inquiry:judging"),
    "learning.inquiry:replaying_narrow": ("single step", "learning.inquiry:replaying_histories_narrow"),
    "learning.inquiry:replaying": ("single step", "learning.inquiry:replaying_histories"),
    "learning.inquiry:replay_choice": ("single step", "learning.inquiry:choosing_histories"),
}

WORKLOADS: tuple[tuple[str, str, str, tuple[str, ...], tuple[str, ...]], ...] = (
    ("planning", "planning:batched", "planning", (), ()),
    ("changing risk, mappings", "planning:mapped_risk", "planning", ("--entry", "risk_prices"), ()),
    ("changing risk, packed", "planning:changing_risk", "planning", ("--entry", "risk_prices"), ()),
    ("route risk, charges", "planning:route_charges", "planning", ("--entry", "route_bounds"), ()),
    ("route risk, composite", "planning:package_risk", "planning",
     ("--entry", "route_bounds", "--entry", "risk_prices"), ()),
    ("inverse fit, installed", "planning:installed_inverse", "planning", ("--entry", "inverse_paths"), ()),
    ("inverse fit, changing", "planning:changing_inverse", "planning", ("--entry", "inverse_paths"), ()),
    ("inverse fit, fresh", "planning:inverse", "planning", ("--entry", "inverse_paths"), ()),
    ("posterior move forecasts", "planning:expected_moves", "planning", ("--entry", "expected_moves"), ()),
    ("goal inference and forecast", "planning:infer_and_forecast", "planning",
     ("--entry", "infer_goals_into", "--entry", "expected_moves"), ()),
    ("changing forecast queries", "planning:changing_forecasts", "planning", ("--entry", "expected_moves"), ()),
    ("goal inference, installed", "planning:watching", "planning", ("--entry", "infer_goals_into"), ()),
    ("goal inference, encoded", "planning:encoded_watching", "planning", ("--entry", "infer_goals_into"), ()),
    ("goal inference, integer labels", "planning:labeled_watching", "planning",
     ("--entry", "infer_labeled_goals_into"), ()),
    ("goal inference, tuples", "planning:changing_watching", "planning", ("--entry", "infer_goals_into"), ()),
    ("goal inference, discovery", "planning:reachable_watching", "goal_model", ("--entry", "reachable"), ()),
    ("goal inference, finite model", "planning:finite_watching", "goal_model", (), ()),
    ("goal inference, fresh", "planning:fresh_watching", "planning", ("--entry", "infer_goals_into"), ()),
    ("planning, one request", "planning:single", "planning", ("--entry", "register_ground", "--entry", "minimum"), ()),
    ("installation, changing scopes", "planning:binding_installation", "planning", ("--entry", "install_joined"), ()),
    ("installation, distinct plans", "planning:distinct_installation", "planning", ("--entry", "scoped_shallow"), ()),
    ("installation, decoded plans", "planning:decoded_installation", "planning", ("--entry", "scoped_shallow"), ()),
    ("installation, changing scopes, batched", "planning:batched_installation", "planning", ("--entry", "scoped_shallow"), ()),
    ("scoped prices, eight changing inputs", "planning:changing_inputs", "planning", ("--entry", "scoped"), ()),
    ("scoped prices, all subsets", "planning:all_subsets", "planning", ("--entry", "scoped"), ()),
    ("scoped prices, eight bound frames", "planning:bound_eight", "planning", ("--entry", "scoped"), ()),
    ("scoped prices, bound subsets", "planning:bound_subsets", "planning", ("--entry", "scoped"), ()),
    ("scoped prices, eight streamed frames", "planning:stream_eight", "planning", ("--entry", "scoped"), ()),
    ("scoped prices, streamed subsets", "planning:stream_subsets", "planning", ("--entry", "scoped"), ()),
    ("scoped prices, independent inputs", "planning:independent_inputs", "planning", ("--entry", "scoped"), ()),
    ("scoped prices, packed inputs", "planning:packed_inputs", "planning", ("--entry", "scoped_packed"), ()),
    ("changing sources, one request", "planning:changing_sources", "planning", ("--entry", "forward", "--entry", "map_witness"), ()),
    ("changing sources, batched", "planning:source_batch", "planning", ("--entry", "map_batch"), ()),
    ("scoped sources, batched", "planning:scoped_source_batch", "planning", ("--entry", "map_batch"), ()),
    ("indexed sources, batched", "planning:indexed_source_batch", "planning", ("--entry", "map_indexed_batch"), ()),
    ("competing producers, one request", "planning:competing", "planning", ("--entry", "ordered_solve", "--entry", "extract"), ()),
    ("competing producers, minimum cost", "planning:competing_batch", "planning",
     ("--entry", "ordered_solve", "--calls-per-batch", "2"), ()),
    ("competing producers, catalog", "planning:competing_catalog", "planning", ("--entry", "ordered_witnesses"), ()),
    ("late sources", "planning:late_sources", "planning", ("--entry", "ordered_witnesses"), ()),
    ("forward catalog", "planning:forward_catalog", "planning", ("--entry", "ordered_witnesses"), ()),
    ("first map witnesses", "planning:first_maps", "planning", ("--entry", "witnesses"), ()),
    ("installed catalog", "planning:installed_catalog", "planning", ("--entry", "witnesses"), ()),
    ("route catalog", "planning:route_catalog", "planning", ("--entry", "witnesses"), ()),
    ("positional arguments, one witness at a time", "planning:repeated_arguments", "planning", ("--entry", "shallow", "--calls-per-batch", "8", "--entry", "stable", "--calls-per-batch", "8"), ()),
    ("positional arguments, packed", "planning:packed_arguments", "planning", ("--entry", "witnesses"), ()),
    ("positional arguments, batched", "planning:batched_arguments", "planning", ("--entry", "witnesses"), ()),
    ("nested sources", "planning:nested_sources", "planning", ("--entry", "coverage"), ()),
    ("nested sources, batched", "planning:nested_batch", "planning", ("--entry", "coverage_batch"), ()),
    ("ordered prefixes", "planning:ordered_prefixes", "planning", ("--entry", "prefixes"), ()),
    ("stable prefixes", "planning:stable_prefixes", "planning", ("--entry", "prefixes"), ()),
    ("shallow depths", "planning:shallow_depths", "planning", ("--entry", "depths"), ()),
    ("pareto fronts", "planning:pareto", "planning", ("--entry", "pareto"), ()),
    ("meaningful choice", "planning:choice", "planning", ("--entry", "meaningful_choice"), ()),
    ("composed witness search", "learning.witness:composed", "episodes", ("--entry", "search_witnesses_packed"), ("PORT_EXPERT",)),
    ("composed witness search, zero room", "learning.witness:composed_zero_room", "episodes",
     ("--entry", "search_witnesses_packed"), ("PORT_EXPERT",)),
    ("witness fit, zero room", "learning.witness:fit_zero_room", "episodes",
     ("--entry", "fit_witnesses_packed"), ("PORT_EXPERT",)),
    ("bottom-up enumeration", "learning.witness:enumeration", "episodes",
     ("--entry", "enumerate_routes"), ("PORT_EXPERT",)),
    ("bottom-up enumeration, zero room", "learning.witness:enumeration_zero_room", "episodes",
     ("--entry", "enumerate_routes_packed"), ("PORT_EXPERT",)),
    ("planning with slots", "grounding.scopes:batched", "planning", ("--entry", "scoped_shallow"), ()),
    ("planning and running with slots", "execution.slots:planned", "planning",
     ("--entry", "scoped_shallow", "--entry", "scoped_slotted", "--with", "episodes:run_slotted_programs:1"),
     ("PORT_EXPERT", "SLOT_EXPERT")),
    ("named channel frames", "page_journal:channel_frames", "indexed_pages", ("--entry", "write_frames_encoded"), ()),
    ("named channel steps", "page_journal:channel_steps", "indexed_pages", ("--entry", "advance_encoded"), ()),
    ("named channel points", "page_journal:channel_points", "indexed_pages", ("--entry", "read_working_into"), ()),
    ("indexed pages, dictionary writes", "page_journal:indexed_changes", "indexed_pages", ("--entry", "update"), ()),
    ("indexed pages, bound writes", "page_journal:indexed_bound", "indexed_pages", ("--entry", "update_encoded"), ()),
    ("indexed pages, writes", "page_journal:indexed_encoded", "indexed_pages", ("--entry", "update_encoded"), ()),
    ("indexed record fixed forced eviction", "page_journal:fixed_forced_eviction", "indexed_pages",
     ("--entry", "evict_text_summary", "--entry", "append_bound_records", "--with", "episodes:sample_order:1"), ()),
    ("indexed record fixed eviction", "page_journal:fixed_eviction", "indexed_pages",
     ("--entry", "evict_text_summary", "--entry", "append_bound_records"), ()),
    ("indexed record native forced eviction", "page_journal:native_forced_eviction", "indexed_pages",
     ("--entry", "evict_text_summary", "--entry", "append_record_columns", "--entry", "valid_text_evidence",
      "--entry", "lookup_record_runs", "--with", "episodes:seed_shuffle:1", "--with", "episodes:pack_retained:1",
      "--with", "episodes:pool_suffix:1", "--with", "episodes:withdraw_cases:1"), ()),
    ("indexed record payload forced eviction", "page_journal:payload_forced_eviction", "indexed_pages",
     ("--entry", "evict_text_summary", "--entry", "append_record_columns", "--entry", "valid_text_evidence",
      "--entry", "lookup_text_payloads", "--with", "episodes:seed_shuffle:1", "--with", "episodes:pack_retained:1",
      "--with", "episodes:pool_suffix:1", "--with", "episodes:withdraw_cases:1"), ()),
    ("indexed record sliced forced eviction", "page_journal:sliced_forced_eviction", "indexed_pages",
     ("--entry", "evict_text_summary", "--entry", "append_record_columns", "--entry", "valid_text_evidence",
      "--entry", "lookup_columns", "--with", "episodes:seed_shuffle:1",
      "--with", "episodes:pool_suffix:1", "--with", "episodes:withdraw_cases:1"), ()),
    ("indexed record forced eviction", "page_journal:forced_eviction", "indexed_pages",
     ("--entry", "evict_text_summary", "--entry", "append_record_columns", "--entry", "valid_text_evidence",
      "--with", "episodes:sample_order:1"), ()),
    ("indexed record eviction", "page_journal:record_eviction", "indexed_pages",
     ("--entry", "evict_text_summary", "--entry", "append_record_columns"), ()),
    ("acquisition history hits", "learning.testing:history_hits", "indexed_pages",
     ("--entry", "refresh_history", "--calls-per-batch", "32"), ()),
    ("acquisition history batch hits", "learning.testing:batched_history_hits", "indexed_pages",
     ("--entry", "refresh_history_batch"), ()),
    ("acquisition history batch refresh", "learning.testing:dirty_history_hits", "indexed_pages",
     ("--entry", "refresh_history_batch", "--entry", "retained_at_cursor"), ()),
    ("acquisition history replay", "learning.testing:history_replay", "indexed_pages", ("--entry", "replay_history"), ()),
    ("indexed record mixed records", "page_journal:mixed_records", "indexed_pages",
     ("--entry", "lookup_record_runs", "--calls-per-batch", "5"), ()),
    ("indexed record mixed payloads", "page_journal:mixed_payloads", "indexed_pages",
     ("--entry", "lookup_text_payloads", "--calls-per-batch", "5"), ()),
    ("indexed record mixed columns", "page_journal:mixed_columns", "indexed_pages",
     ("--entry", "lookup_columns", "--calls-per-batch", "5"), ()),
    ("indexed record turnover", "page_journal:record_turnover", "indexed_pages",
     ("--entry", "replace_records"), ()),
    ("indexed pages, compaction", "page_journal:indexed_compaction", "indexed_pages", ("--entry", "compact_to"), ()),
    ("indexed pages, reads", "page_journal:indexed_points", "indexed_pages", ("--entry", "read_encoded_into"), ()),
    ("shared working memory, steps", "page_journal:shared_working_steps", "working_memory", ("--entry", "advance_encoded"), ()),
    ("shared working memory, reads", "page_journal:shared_working_points", "working_memory", ("--entry", "read_encoded_into"), ()),
    ("indexed working memory, steps", "page_journal:indexed_working_steps", "working_memory", ("--entry", "advance_encoded"), ()),
    ("indexed working memory, reads", "page_journal:indexed_working_points", "working_memory", ("--entry", "read_encoded_into"), ()),
    ("working memory, steps", "page_journal:working_steps", "page_journal", ("--entry", "advance_encoded"), ()),
    ("journal writes, encoded", "page_journal:encoded", "page_journal", ("--entry", "write_encoded"), ()),
    ("journal writes, labeled", "page_journal:labeled", "page_journal", ("--entry", "write_labeled"), ()),
    ("journal reads, encoded", "page_journal:encoded_reads", "page_journal", ("--entry", "read_into"), ()),
    ("journal reads, cached points", "page_journal:cached_points", "page_journal", ("--entry", "read_cached_into"), ()),
    ("journal reads, uncached points", "page_journal:uncached_points", "page_journal", ("--entry", "read_cached_into"), ()),
    ("shared working memory, long history", "page_journal:shared_long_history", "working_memory",
     ("--entry", "advance_encoded"), ()),
    ("journal, long history", "page_journal:long_history", "page_journal", ("--entry", "advance_encoded"), ()),
    ("record turnover, one record at a time", "page_journal:record_turnover_scalar", "indexed_pages",
     ("--entry", "remove_record", "--entry", "append_record", "--calls-per-batch", "16", "--calls-per-batch", "16"), ()),
    ("residency, bounded", "residency:bounded", "residency", ("--entry", "replay"), ()),
    ("working memory, reads", "page_journal:working_points", "page_journal", ("--entry", "read_working_into"), ()),
    ("residency", "residency:encoded", "residency", (), ()),
    ("residency, indexed working memory", "page_journal:indexed_working_replay", "working_memory",
     ("--entry", "read_and_replay_into"), ()),
    ("residency, shared working memory", "page_journal:shared_working_replay", "working_memory",
     ("--entry", "read_and_replay_into"), ()),
    ("residency, fused indexed reads", "page_journal:fused_points", "indexed_pages", ("--entry", "read_and_replay_into"), ()),
    ("residency, indexed reads", "page_journal:replayed_points", "indexed_pages",
     ("--entry", "read_working_into", "--with", "residency:replay_reads:1"), ()),
    ("residency, points", "residency:points", "residency", ("--entry", "replay_points"), ()),
    ("residency, journal sweep", "residency:point_sweep", "residency",
     ("--entry", "capture_compact", "--entry", "replay_compact", "--calls-per-batch", "1", "--calls-per-batch", "2"), ()),
    ("residency, labeled", "residency:labeled", "residency", ("--entry", "replay_compact"), ()),
    ("residency, lessons", "residency:lessons", "residency", ("--entry", "lessons"), ()),
    ("residency, compact lessons", "residency:compact_lessons", "residency", ("--entry", "lessons_compact"), ()),
    ("residency, captured", "residency:captured", "residency", ("--entry", "replay_compact"), ()),
    ("residency, fresh", "residency:fresh", "residency", ("--entry", "replay_compact"), ()),
    ("prefetch replay", "residency:dependent", "residency", ("--entry", "replay_prefetch"), ()),
    ("prefetch selection", "residency:prefetch", "residency", ("--entry", "prefetch"), ()),
    ("read associations", "residency:groups", "residency", ("--entry", "read_groups"), ()),
    ("training, trust", "learning.trust:fitting", "episodes", ("--entry", "fit_trust"), ()),
    ("prototype fitting, tuples", "learning.acquisition:prototype_fit", "prototypes", ("--entry", "fit_centers"), ()),
    ("prototype fitting, packed", "learning.acquisition:prototype_packed", "prototypes", ("--entry", "fit_centers"), ()),
    ("centroid fitting, tuples", "learning.acquisition:centroid_fit", "prototypes", ("--entry", "fit_centers"), ()),
    ("centroid fitting, packed", "learning.acquisition:centroid_packed", "prototypes", ("--entry", "fit_centers"), ()),
    ("scalar regression, tuples", "learning.acquisition:scalar_fit", "episodes", ("--entry", "scalar_regression"), ()),
    ("scalar regression, changing feedback", "learning.acquisition:scalar_feedback", "episodes", ("--entry", "scalar_regression"), ()),
    ("scalar regression, changing tuples", "learning.acquisition:scalar_replaced", "episodes", ("--entry", "scalar_regression"), ()),
    ("scalar regression, interleaved tuple and packed inputs", "learning.acquisition:scalar_interleaved", "episodes", ("--entry", "scalar_regression"), ()),
    ("scalar regression, rotating tuples", "learning.acquisition:scalar_rotating", "episodes", ("--entry", "scalar_regression"), ()),
    ("scalar regression, mixed", "learning.acquisition:scalar_mixed", "episodes", ("--entry", "scalar_regression"), ()),
    ("scalar regression, packed", "learning.acquisition:scalar_packed", "episodes", ("--entry", "scalar_regression"), ()),
    ("scalar regression, changing", "learning.acquisition:scalar_changing", "episodes", ("--entry", "scalar_regression"), ()),
    ("training, interfaces from tuples", "learning.acquisition:vector_fit", "episodes", ("--entry", "fit_affine"), ()),
    ("training, interfaces", "learning.acquisition:packed_fit", "episodes", ("--entry", "fit_affine"), ()),
    ("regression projection, Python rows", "learning.acquisition:centered_projection", "episodes",
     ("--entry", "centered_regression"), ()),
    ("regression projection, packed", "learning.acquisition:packed_projection", "episodes",
     ("--entry", "centered_regression"), ()),
    ("polynomial regression, snapshots", "learning.acquisition:polynomial_snapshots", "episodes",
     ("--entry", "grow_polynomial_projections"), ()),
    ("polynomial regression, packed", "learning.acquisition:polynomial_packed", "episodes",
     ("--entry", "grow_polynomial_projections"), ()),
    ("polynomial regression, retained fit", "learning.acquisition:polynomial_retained_fit", "episodes",
     ("--entry", "grow_polynomial_projections"), ()),
    ("polynomial prediction", "learning.acquisition:polynomial_prediction", "episodes",
     ("--entry", "project_polynomial_rows"), ()),
    ("polynomial regression from graph argument rows", "learning.acquisition:polynomial_graph_rows", "episodes",
     ("--entry", "grow_polynomial_graph"), ("FP64_ROWS",)),
    ("polynomial regression from callbacks", "learning.acquisition:polynomial_graph_callbacks", "episodes",
     ("--entry", "grow_polynomial_projections"), ()),
    ("polynomial regression from a graph", "learning.acquisition:polynomial_graph", "episodes",
     ("--entry", "grow_polynomial_graph"), ("FP64_ROWS",)),
    ("centered regression from a graph", "learning.acquisition:centered_graph", "episodes",
     ("--entry", "fit_centered_graph"), ("FP64_ROWS",)),
    ("centered regression from a mapped graph", "learning.acquisition:centered_mapped_graph", "episodes",
     ("--entry", "fit_centered_mapped_graph"), ("FP64_MAP_ROWS",)),
    ("polynomial regression from a mapped graph", "learning.acquisition:polynomial_mapped_graph", "episodes",
     ("--entry", "grow_polynomial_mapped_graph"), ("FP64_MAP_ROWS",)),
    ("polynomial regression from a graph, Python decode", "learning.acquisition:polynomial_graph_reference", "episodes",
     ("--entry", "run_prepared_graph", "--entry", "grow_polynomial_projections"), ("FP64_ROWS",)),
    ("replay", "retained_replay:native", "episodes", ("--entry", "replay"), ("EXPERT", "HESITANT")),
    ("replay, composed graphs", "retained_replay:composed", "episodes", ("--entry", "replay_graphs"), ("PORTS",)),
    ("replay, guarded graph catalog", "retained_replay:guarded_graph", "indexed_pages",
     ("--entry", "admit_indexed_graph", "--with", "episodes:prepare_explicit_graph:0"),
     ("PORTS",)),
    ("replay, composed graphs, Python scoring", "retained_replay:composed_reference", "episodes",
     ("--entry", "run_prepared_graph", "--calls-per-batch", "2"), ("PORTS",)),
    ("consolidation, Python fitter", "learning.consolidation:consolidating", "episodes",
     ("--entry", "record_answers", "--entry", "replay"), ("EXPERT", "HESITANT")),
    ("consolidation, native fitter", "learning.consolidation:fitting", "episodes",
     ("--entry", "consolidate_fitted"), ("EXPERT", "LEARNER")),
    ("consolidation, selection", "learning.consolidation:selecting", "episodes",
     ("--entry", "consolidate_selected"), ("EXPERT", "HESITANT")),
    ("acquisition", "learning.testing:acquiring", "episodes",
     ("--entry", "loss_test", "--with", "stats:decision_cutoffs:1/16"), ("EXPERT", "JUDGE")),
    ("acquisition, native learner", "learning.testing:acquiring_fitted", "episodes", ("--entry", "acquire_fitted"),
     ("LEARNER", "JUDGE")),
    ("acquisition, native source", "learning.testing:acquiring_sourced", "episodes", ("--entry", "acquire_sourced"),
     ("LEARNER", "JUDGE", "SOURCE")),
    ("acquisition, native independent streams", "learning.testing:acquiring_source_rows", "episodes",
     ("--entry", "acquire_source_rows"), ("LEARNER", "JUDGE", "SOURCE")),
    ("acquisition, packed series", "learning.testing:acquiring_packed_series", "episodes",
     ("--entry", "acquire_packed_series"), ("LEARNER", "JUDGE")),
    ("acquisition, source series", "learning.testing:acquiring_source_series", "episodes",
     ("--entry", "acquire_source_series"), ("LEARNER", "JUDGE", "SOURCE")),
    ("certification", "learning.testing:streamed_certifying", "episodes", ("--entry", "loss_tests"),
     ("EXPERT", "JUDGE")),
    ("evaluation", "learning.testing:streamed_evaluating", "episodes", ("--entry", "score_windows"), ("EXPERT", "JUDGE")),
    ("routing", "choosing:routed", "episodes", ("--entry", "run_routed"),
     ("DESCRIBER", "EXPERT", "HESITANT", "ROUTER")),
    ("contingent decisions", "branching:decisions", "branching", (), ()),
    ("contingent decisions, encoded", "branching:encoded_decisions", "branching", (), ()),
    ("contingent policies", "branching:policies", "branching", ("--entry", "plan"), ()),
    ("stochastic policies", "branching:stochastic_policies", "branching", ("--entry", "stochastic_plan"), ()),
    ("retained stochastic search", "branching:retained_search", "branching",
     ("--entry", "stochastic_retain", "--entry", "retained_decision", "--entry", "actions_after"), ()),
    ("retained policy, 2 outcomes", "branching:retained_pair", "branching", ("--entry", "actions_after"), ()),
    ("retained policy, 16 outcomes", "branching:retained_medium", "branching", ("--entry", "actions_after"), ()),
    ("retained policy, 128 outcomes", "branching:retained_wide", "branching", ("--entry", "actions_after"), ()),
    ("horizon decisions", "horizon:decisions", "horizon", (), ()),
    ("horizon decisions, prepared", "horizon:prepared_decisions", "horizon", (), ()),
    ("horizon decisions, encoded", "horizon:encoded_decisions", "horizon", (), ()),
    ("adaptive planning, encoded", "adaptive:encoded_visits", "adaptive", (), ()),
    ("simulation, encoded", "adaptive:encoded_simulations", "adaptive", ("--entry", "simulate"), ()),
    ("simulation", "adaptive:simulations", "adaptive", ("--entry", "simulate"), ()),
    ("causal inference", "causal:encoded_queries", "causal", ("--entry", "infer_into"), ()),
    ("causal learning, separate flags", "causal:flagged_learning", "causal", ("--entry", "observe_flagged_structures"), ()),
    ("causal learning", "causal:encoded_learning", "causal", ("--entry", "observe_structures"), ()),
    ("forecasting", "forecasting:encoded_episodes", "forecasting", (), ()),
    ("causal inference, labeled", "causal:queries", "causal", (), ()),
    ("causal learning, encoded posterior", "causal:encoded_posterior", "causal", ("--entry", "learn_structures"), ()),
    ("causal learning, generated posterior", "causal:generated_posterior", "causal", ("--entry", "update_learner"), ()),
    ("causal learning, labeled", "causal:learning", "causal", ("--entry", "learn_structures"), ()),
    ("causal intervention scores", "causal:information", "causal", ("--entry", "structure_telling"), ()),
    ("causal graph search, setup", "causal:graph_search", "causal", ("--entry", "enumerate_structures"), ()),
    ("causal learner installation", "causal:graph_installation", "causal",
     ("--entry", "generate_learner", "--entry", "candidate_count"), ()),
    ("forecasting, labeled", "forecasting:episodes", "forecasting", (), ()),
    ("simulation visits", "adaptive:visits", "adaptive", ("--entry", "run"), ()),
    ("routing, three routers", "choosing:routers", "episodes", ("--entry", "run_routed"), ("DESCRIBER", "EXPERT", "HESITANT", "ROUTER")),
    ("routing, exploring", "choosing:exploring", "episodes", ("--entry", "run_routed"), ("DESCRIBER", "EXPERT", "HESITANT", "ROUTER")),
    ("running slotted choices", "execution.slots:choosing", "episodes", ("--entry", "run_slotted_graph"), ("PORT_EXPERT", "SLOT_EXPERT")),
    ("fitted interface, applying", "learning.acquisition:applying", "episodes", ("--entry", "apply_affine"), ()),
    ("certification, sustained", "learning.testing:sustained_certifying", "episodes", ("--entry", "loss_test"), ("EXPERT", "JUDGE")),
    ("evaluation, sustained", "learning.testing:sustained_evaluating", "episodes", ("--entry", "score"), ("EXPERT", "JUDGE")),
    ("training, trust from cold", "learning.trust:fitting_cold", "episodes", ("--entry", "fit_trust"), ()),
    ("decoding", "inference.decoding:batched", "decoding", (), ()),
    ("grouped probabilities", "inference.decoding:probabilities", "decoding", ("--entry", "calibrated_columns_into"), ()),
    ("grouped log probabilities", "inference.decoding:log_probabilities", "decoding", ("--entry", "calibrated_columns_into"), ()),
    ("grouped probabilities FP32", "inference.decoding:probabilities_f32", "decoding", ("--entry", "calibrated_probabilities_f32_into"), ()),
    ("grouped log probabilities FP32", "inference.decoding:log_probabilities_f32", "decoding", ("--entry", "calibrated_columns_f32_into"), ()),
    ("grouped calibration", "inference.decoding:calibration", "decoding", ("--entry", "calibration_loss_grid_stable"), ()),
    ("witness execution", "execution.streams:witness_execution", "episodes",
     ("--entry", "run_witness"), ("EXPERT",)),
    ("prepared witness execution", "execution.streams:prepared_witness_execution", "episodes",
     ("--entry", "run_prepared_witness"), ("EXPERT",)),
    ("batched witness execution", "execution.streams:batched_witness_execution", "episodes",
     ("--entry", "run_prepared_witness_batches"), ("EXPERT",)),
    ("graph execution", "execution.streams:graph_execution", "episodes",
     ("--entry", "run_graph"), ("PORT_EXPERT",)),
    ("prepared graph execution", "execution.streams:prepared_graph_execution", "episodes",
     ("--entry", "run_prepared_graph"), ("PORT_EXPERT",)),
    ("polymorphic graph execution", "execution.streams:polymorphic_graph_execution", "episodes",
     ("--entry", "run_prepared_graph"), ("PORT_EXPERT",)),
    ("expert execution", "execution.streams:sequence_execution", "episodes",
     ("--entry", "run_sequence_map"), ("PORT_EXPERT",)),
    ("nested sequence execution", "execution.streams:nested_sequence_execution", "episodes",
     ("--entry", "run_nested_map"), ("PORT_EXPERT",)),
    ("computed sequence execution", "execution.streams:computed_sequence_execution", "episodes",
     ("--entry", "run_computed_map"), ("PORT_EXPERT", "SEQUENCE_SOURCE")),
    ("polymorphic sequence execution", "execution.streams:polymorphic_sequence_execution", "episodes",
     ("--entry", "run_computed_map"), ("PORT_EXPERT", "SEQUENCE_SOURCE")),
    ("nested computed sequence execution", "execution.streams:nested_computed_sequence_execution", "episodes",
     ("--entry", "run_computed_map"), ("PORT_EXPERT", "SEQUENCE_SOURCE")),
    ("computed inner sequence execution", "execution.streams:computed_inner_sequence_execution", "episodes",
     ("--entry", "run_inner_computed_map"), ("PORT_EXPERT", "SEQUENCE_SOURCE")),
    ("graph map execution", "execution.streams:graph_map_execution", "episodes",
     ("--entry", "run_graph_maps"), ("PORT_EXPERT", "SEQUENCE_SOURCE")),
    ("relevance replay", "learning.inquiry:replaying", "episodes", ("--entry", "relevance_replay"), ()),
    ("relevance replay choice", "learning.inquiry:replay_choice", "episodes",
     ("--entry", "relevance_replay_choice"), ()),
    ("relevance replay, narrow", "learning.inquiry:replaying_narrow", "episodes", ("--entry", "relevance_replay"), ()),
    ("relevance replay, independent histories", "learning.inquiry:replaying_histories", "episodes", ("--entry", "relevance_replay"), ()),
    ("relevance replay, reused workspace", "learning.inquiry:replaying_workspaces", "episodes",
     ("--entry", "relevance_replay"), ()),
    ("relevance replay, narrow independent histories", "learning.inquiry:replaying_histories_narrow", "episodes", ("--entry", "relevance_replay"), ()),
    ("relevance choice, independent histories", "learning.inquiry:choosing_histories", "episodes",
     ("--entry", "relevance_choices"), ()),
    ("relevance choice, narrow independent histories", "learning.inquiry:choosing_histories_narrow", "episodes",
     ("--entry", "relevance_choices"), ()),
    ("inquiry rebuild, 64", "learning.inquiry:rebuilding", "episodes",
     ("--entry", "project_images", "--entry", "relevance_replay"), ()),
    ("inquiry rebuild, 1024", "learning.inquiry:rebuilding_long", "episodes",
     ("--entry", "project_images", "--entry", "relevance_replay"), ()),
    ("inquiry candidate costs", "learning.inquiry:costing", "episodes",
     ("--entry", "image_set_costs"), ()),
    ("inquiry append", "learning.inquiry:appending", "episodes",
     ("--entry", "view_replay", "--entry", "relevance_projected_replay",
      "--calls-per-batch", "2", "--calls-per-batch", "2"), ()),
    ("inquiry append, packed verdicts", "learning.inquiry:appending_typed", "episodes",
     ("--entry", "view_replay", "--entry", "relevance_projected_replay",
      "--calls-per-batch", "2", "--calls-per-batch", "2"), ()),
    ("inquiry append, numeric actions and verdicts", "learning.inquiry:appending_indexed", "episodes",
     INDEXED_INQUIRY_ENTRIES, ()),
    ("inquiry append and vote, numeric columns", "learning.inquiry:appending_and_voting_indexed", "episodes",
     INDEXED_INQUIRY_ENTRIES, ()),
    ("inquiry native schedule", "learning.inquiry:replaying_indexed_schedule", "episodes",
     ("--entry", "replay_indexed_inquiry"), ()),
    ("inquiry native schedule, 64 batches", "learning.inquiry:replaying_sustained_indexed_schedule", "episodes",
     ("--entry", "replay_indexed_inquiry"), ()),
    ("inquiry retained session, 64 batches", "learning.inquiry:replaying_retained_indexed_batches", "episodes",
     ("--entry", "step_retained_inquiry", "--calls-per-batch", "64", "--entry", "close_indexed_inquiry", "--calls-per-batch", "1"), ()),
    ("inquiry retained session, 64 packed batches", "learning.inquiry:replaying_retained_packed_batches", "episodes",
     ("--entry", "step_retained_inquiry", "--calls-per-batch", "64", "--entry", "close_indexed_inquiry", "--calls-per-batch", "1"), ()),
    ("inquiry retained windows, 16 batches per call", "learning.inquiry:replaying_retained_indexed_windows", "episodes",
     ("--entry", "replay_retained_inquiry", "--calls-per-batch", "4", "--entry", "close_indexed_inquiry", "--calls-per-batch", "1"), ()),
    ("inquiry retained windows, 32 batches per call", "learning.inquiry:replaying_retained_indexed_windows_of_32", "episodes",
     ("--entry", "replay_retained_inquiry", "--calls-per-batch", "2", "--entry", "close_indexed_inquiry", "--calls-per-batch", "1"), ()),
    ("inquiry retained windows, prepared labels", "learning.inquiry:replaying_prepared_label_windows", "episodes",
     ("--entry", "replay_retained_inquiry", "--calls-per-batch", "2", "--entry", "close_indexed_inquiry", "--calls-per-batch", "1"), ()),
    ("inquiry retained windows, fresh labels", "learning.inquiry:replaying_fresh_label_windows", "episodes",
     ("--entry", "replay_retained_inquiry", "--calls-per-batch", "2",
      "--entry", "match_text_catalog_actions", "--calls-per-batch", "4",
      "--entry", "close_indexed_inquiry", "--calls-per-batch", "1"), ()),
    ("live judging", "learning.inquiry:judging", "episodes", ("--entry", "inquire"), ("WORLD",)),
)


# Pin work independently of providers. Acquisition counts validation cases only.
# Inquiry counts judgements, candidate subsets for costing, or live world steps.
FIXED_STEPS_PER_BATCH = {
    "learning.inquiry:replaying": 64,
    "learning.inquiry:replaying_narrow": 64,
    "learning.inquiry:replay_choice": 64,
    "learning.inquiry:replaying_histories": 64 * 64,
    "learning.inquiry:replaying_histories_narrow": 64 * 64,
    "learning.inquiry:replaying_workspaces": 64 * 64,
    "learning.inquiry:choosing_histories": 64 * 64,
    "learning.inquiry:choosing_histories_narrow": 64 * 64,
    "learning.inquiry:rebuilding": 64,
    "learning.inquiry:rebuilding_long": 1024,
    "learning.inquiry:costing": 20,
    "learning.inquiry:appending": 32 + 1024,
    "learning.inquiry:appending_typed": 32 + 1024,
    "learning.inquiry:appending_indexed": 32 + 1024,
    "learning.inquiry:appending_and_voting_indexed": 32 + 1024,
    "learning.inquiry:replaying_indexed_schedule": 32 + 1024,
    "learning.inquiry:replaying_sustained_indexed_schedule": 64 * 512,
    "learning.inquiry:replaying_retained_indexed_batches": 64 * 512,
    "learning.inquiry:replaying_retained_packed_batches": 64 * 512,
    "learning.inquiry:replaying_retained_indexed_windows": 64 * 512,
    "learning.inquiry:replaying_retained_indexed_windows_of_32": 64 * 512,
    "learning.inquiry:replaying_prepared_label_windows": 64 * 512,
    "learning.inquiry:replaying_fresh_label_windows": 64 * 512,
    "learning.inquiry:judging": 400,
    "learning.testing:acquiring": 16_384,
    "learning.testing:acquiring_fitted": 16_384,
    "learning.testing:acquiring_sourced": 16_384,
    "learning.testing:acquiring_source_rows": 16 * 4096,
    "learning.testing:acquiring_packed_series": 8 * 16_384,
    "learning.testing:acquiring_source_series": 8 * 16_384,
    "learning.testing:streamed_certifying": 4 * 16_384,
    "learning.testing:streamed_evaluating": 4 * 16_384,
    "learning.testing:sustained_certifying": 16_384,
    "learning.testing:sustained_evaluating": 16_384,
}

DEFAULT_SAMPLES = 5


def cpu_status(samples: list[dict[str, int | float]], budget: int) -> dict[str, int | bool]:
    """Apply all three ceilings independently to every unrounded sample."""
    if budget not in (1, 5, 10) or not samples:
        raise ValueError("expected CPU samples and a 1%, 5% or 10% budget")
    # Compare exact clock ratios. A float can round a one-nanosecond
    # overrun down to the threshold on a sufficiently long aggregate.
    peak = Fraction(0)
    for sample in samples:
        share = sample["outside_percent"]
        if type(share) not in (float, int) or not 0 <= share <= 100:
            raise ValueError("invalid outside-Elisa CPU percentage")
        total, inside = sample.get("process_ns"), sample.get("native_ns")
        if (type(total) is not int or type(inside) is not int or not 0 < inside <= total
                or share != 100 * (total - inside) / total):
            raise ValueError("inconsistent process and native CPU times")
        peak = max(peak, Fraction(100 * (total - inside), total))
    return dict(cpu_budget_percent=budget, within_budget=peak <= budget,
                within_10_percent=peak <= 10, within_milestone=peak <= 5, within_stretch=peak <= 1)


def workloads(selected: list[str], budget: int = 1, reports: Path | None = None) -> int:
    with tempfile.TemporaryDirectory() as shared:
        return _workloads(selected, budget, reports, shared)


def _measure(entry: tuple[str, str, str, tuple[str, ...], tuple[str, ...]], budget: int, reports: Path | None,
             environment: dict[str, str]) -> tuple[str, bool | None]:
    """Return table cells and CPU compliance. None indicates a non-CPU failure."""
    name, provider, kernel, arguments, libraries = entry
    missing = [f"NCA_BENCH_{library}" for library in libraries if f"NCA_BENCH_{library}" not in os.environ]
    if missing:
        return f"| {name} | `{provider}` | not run: set {', '.join(missing)} | | | | |", None
    command = [sys.executable, __file__, provider, "--kernel", kernel, "--cpu-budget", str(budget), *arguments]
    path = reports / (provider.replace(":", "-") + ".json") if reports is not None else None
    if path is not None:
        progress = Path(environment["_NCA_CPU_SUITE_BUILD"]) / path.name
        environment = dict(environment, _NCA_CPU_PROGRESS=str(progress))
    try:
        done = subprocess.run(command, env=environment, capture_output=True, text=True, timeout=280)
    except subprocess.TimeoutExpired as error:
        if path is not None:
            def output(data: bytes | str | None) -> str:
                return data.decode(errors="replace") if isinstance(data, bytes) else data or ""

            partial = json.loads(progress.read_text()) if progress.exists() else []
            path.write_text(json.dumps(dict(command=command, returncode=None, timeout_seconds=error.timeout,
                                            partial_samples=partial,
                                            stdout=output(error.stdout), stderr=output(error.stderr)), indent=2))
        return f"| {name} | `{provider}` | timed out | | | | |", None
    if path is not None:
        # Preserve failed controls as well as passing samples.
        path.write_text(json.dumps(dict(command=done.args, returncode=done.returncode,
                                        stdout=done.stdout, stderr=done.stderr), indent=2))
    start = done.stdout.find("{")
    try:
        report = json.loads(done.stdout[start:]) if start >= 0 else {}
        samples = report["samples"]
        if len(samples) != DEFAULT_SAMPLES or report["cpu_budget_percent"] != budget:
            raise ValueError("incomplete sample set or mismatched CPU budget")
        plan = _plan(argparse.ArgumentParser(add_help=False), [provider, "--kernel", kernel, *arguments])
        _verify_evidence(report, plan)
        status = cpu_status(samples, budget)
        shares = [sample["outside_percent"] for sample in samples]
        batch = sum(sample["mean_batch_ms"] for sample in samples) / len(samples)
        compliant: bool | None = bool(status["within_budget"])
        if any(report[key] is not value for key, value in status.items() if key != "cpu_budget_percent"):
            raise ValueError("CPU verdict disagrees with samples")
        if done.returncode != int(not compliant or report["within_growth_budget"] is False):
            raise ValueError(f"unexpected exit {done.returncode} after CPU report")
        if report["within_growth_budget"] is False:
            compliant = None
    except (KeyError, TypeError, ValueError, OverflowError) as error:
        reason = (done.stderr.strip().splitlines() or [f"invalid CPU report ({error})"])[-1]
        return f"| {name} | `{provider}` | failed: {reason[:100]} | | | | |", None
    return (f"| {name} | `{provider}` | {min(shares):.2f}–{max(shares):.2f}% | {batch:.3f} ms | "
            f"{'yes' if status['within_10_percent'] else 'no'} | "
            f"{'yes' if status['within_milestone'] else 'no'} | {'yes' if status['within_stretch'] else 'no'} |"), compliant


def _workloads(selected: list[str], budget: int, reports: Path | None, shared: str) -> int:
    """Run each workload's control in its own process and print one table row each.

    A control listed in ``FORMS`` or ``CONVERSIONS`` is measured and reported like any other,
    but it is not the recurring form of its operation: the budget binds the native control it
    names. Its pass cell names that control, which is measured in the same invocation and
    must comply.
    """
    unknown = [part for part in selected
               if not part or not any(part in provider or part in name for name, provider, *_ in WORKLOADS)]
    if unknown:
        print(f"No workload matches {unknown!r}", file=sys.stderr)
        return 2
    if reports is not None:
        reports.mkdir(parents=True)
    environment = dict(os.environ, _NCA_CPU_SUITE_BUILD=shared, PYTHONPATH=os.pathsep.join(
        (str(Path(__file__).parent), os.environ.get("PYTHONPATH", ""))))
    print(f"CPU budget {budget}% per sample")
    print("| Workload | Control | Outside Elisa | A batch | 10% | 5% | 1% | Pass |\n| --- | --- | --- | --- | --- | --- | --- | --- |")
    entries = {entry[1]: entry for entry in WORKLOADS}
    measured: dict[str, tuple[str, bool | None]] = {}

    def measure(provider: str) -> tuple[str, bool | None]:
        if provider not in measured:
            measured[provider] = _measure(entries[provider], budget, reports, environment)
        return measured[provider]

    requested = [provider for name, provider, *_ in WORKLOADS
                 if not selected or any(part in provider or part in name for part in selected)]
    for name in requested.copy():
        packed = CONVERSIONS.get(name)
        if packed is not None and packed not in requested:
            requested.append(packed)
    displayed = set(requested)
    failed = 0
    for provider in requested:
        cells, compliant = measure(provider)
        form = FORMS.get(provider) or (("object form", CONVERSIONS[provider]) if provider in CONVERSIONS else None)
        if form is None or compliant is None:
            failed += not compliant
            print(f"{cells} {'yes' if compliant else 'no'} |", flush=True)
            continue
        kind, native_provider = form
        native_cells, bound = measure(native_provider)
        if native_provider not in displayed:
            print(f"{native_cells} {'yes' if bound else 'no'} |", flush=True)
            displayed.add(native_provider)
        failed += not bound
        print(f"{cells} {kind} of `{native_provider}`{'' if bound else ', which does not comply'} |", flush=True)
    return 1 if failed else 0


class _Plan(NamedTuple):
    args: argparse.Namespace
    entries: list[str]
    calls: list[int | Fraction]
    boundaries: tuple[str, ...]
    profile_indices: range
    others: dict[str, list[str]]
    other_calls: dict[str, list[Fraction]]


def _plan(common: argparse.ArgumentParser, argv: list[str]) -> _Plan:
    parser = argparse.ArgumentParser(description=__doc__, parents=[common])
    parser.add_argument("provider", help="installed module:factory, or --workloads [NAME ...] for every workload")
    parser.add_argument("--kernel", choices=("episodes", "prototypes", "planning", "goal_model", "causal", "forecasting", "branching", "horizon", "adaptive", "residency", "page_journal", "indexed_pages", "working_memory", "decoding"), default="episodes")
    causal_entries = ("infer_into", "learn_structures", "observe_structures", "observe_flagged_structures", "structure_telling",
                      "enumerate_structures", "compile_structures", "generate_learner", "candidate_count", "update_learner")
    episode_entries = ("search_witnesses", "acquire_source_rows", "acquire_packed_series", "acquire_source_series", "acquire_fitted", "acquire_sourced", "run", "run_witness", "run_prepared_witness", "run_prepared_witness_batches", "run_graph", "prepare_graph", "prepare_explicit_graph", "run_prepared_graph", "grow_polynomial_graph", "fit_centered_graph", "grow_polynomial_mapped_graph", "fit_centered_mapped_graph", "replay_graphs", "run_slotted_graph", "run_slotted_programs",
                       "run_sequence_map", "run_computed_map", "run_nested_map", "run_inner_computed_map",
                       "run_graph_maps", "run_routed", "fit_trust", "least_squares", "scalar_regression", "centered_regression", "fit_polynomial_projection", "grow_polynomial_projections", "project_polynomial_rows", "read_f64_observations", "fit_affine", "apply_affine", "fit_split", "fit_regions", "version_fit", "version_predict", "version_question", "behaviour_classes", "version_narrow", "project_images", "project_readings", "probe_set_costs", "image_set_costs", "view_replay", "relevance_grow_replay", "relevance_replay", "relevance_replay_choice", "relevance_choices", "relevance_options", "inquire", "score_windows", "stage_indexed_judgements", "relevance_projected_replay", "match_text_catalog_actions",
                       "replay_indexed_inquiry", "step_retained_inquiry", "replay_retained_inquiry", "close_indexed_inquiry", "search_witnesses_packed", "fit_witnesses_packed",
                       "enumerate_routes_packed", "enumerate_routes")
    branching_entries = ("stochastic_retain", "retained_decision", "actions_after", "plan", "stochastic_decide", "stochastic_plan")
    parser.add_argument("--entry", choices=("fit_centers", "fresh", "reachable", "calibration_loss_grid_stable", "calibrated_columns_into", "calibrated_columns_f32_into", "calibrated_probabilities_f32_into", *episode_entries, *causal_entries, *branching_entries, "replay", "replay_compact", "record_answers", "consolidate_selected", "consolidate_fitted", "compact_parameters", "sample", "loss_test", "loss_tests", "score", "replay_points", "capture_compact", "replay_reads", "lessons", "lessons_compact", "replay_prefetch", "prefetch", "read_groups", "simulate", "inverse", "inverse_paths", "infer_goals", "infer_goals_into", "expected_moves", "infer_labeled_goals_into", "meaningful_choice", "solve", "pareto", "join", "install", "scoped", "scoped_packed",
                                            "minimum", "ordered_solve", "ordered_pareto", "populate", "register_ground", "map_sources", "map_sources_into", "write", "write_labeled", "write_encoded", "advance_encoded", "update", "update_encoded", "compact_to", "append_bound_records", "lookup_records", "lookup_payloads", "lookup_text_records", "lookup_record_runs", "replay_payloads", "replay_history", "refresh_history", "retained_at_cursor", "refresh_history_batch", "read_records", "decode_record", "lookup_text_payloads", "lookup_columns", "replay_indexed_graphs", "admit_indexed_graph", "valid_record_evidence", "valid_text_evidence", "evict_encoded_into", "evict_text_summary", "evict_text_into", "evict_records_into", "append_record_columns", "remove_record", "append_record", "replace_records", "write_frames_encoded", "read_into", "read_encoded_into", "read_cached_into", "read_working_into", "read_and_replay_into",
                                            "forward", "specialize", "ground", "install_joined", "install_scoped", "scoped_shallow", "scoped_slotted", "generations", "positional", "map_witness", "map_batch", "map_indexed_batch", "coverage", "coverage_batch", "witnesses", "ordered_witnesses", "stable", "shallow", "prefixes", "depths", "extract", "risk_prices", "route_bounds"),
                        action="append", help="native operation (repeat for multiple operations)")
    parser.add_argument("--with", dest="others", action="append", default=[], metavar="KERNEL:ENTRY:CALLS",
                        help="expected calls per batch to an entry in another kernel, 0 for warmup only (repeat)")
    parser.add_argument("--profile-host", action="store_true",
                        help="also time host-charged calls without crediting them as native CPU")
    parser.add_argument("--batches", type=int, default=32)
    parser.add_argument("--calls-per-batch", type=int, action="append",
                        help="one count for all entries or repeat in entry order (default 1)")
    parser.add_argument("--samples", type=int, default=DEFAULT_SAMPLES)
    parser.add_argument("--max-growth-bytes", type=int,
                        help="limit process peak RSS growth across timed samples after warmup")
    args = parser.parse_args(argv)
    if args.max_growth_bytes is not None and args.max_growth_bytes < 0:
        parser.error("expected a nonnegative memory growth limit")
    if args.entry and args.kernel in ("forecasting", "horizon"):
        parser.error("the selected kernel has one timed entry")
    # The entries of each kernel that names its own; the planning kernel has those no other names.
    owned = {"prototypes": ("fit_centers",), "goal_model": ("fresh", "reachable"), "episodes": (*episode_entries, "replay", "record_answers", "consolidate_selected", "consolidate_fitted", "compact_parameters", "sample", "loss_test", "loss_tests", "score"), "causal": causal_entries, "branching": branching_entries,
             "residency": ("replay", "replay_compact", "replay_points", "capture_compact", "replay_reads", "lessons", "lessons_compact", "replay_prefetch", "prefetch", "read_groups"), "adaptive": ("run", "simulate"), "decoding": ("decode_many", "calibration_loss_grid_stable", "calibrated_columns_into", "calibrated_columns_f32_into", "calibrated_probabilities_f32_into"),
             "indexed_pages": ("read_encoded_into", "read_into", "update", "update_encoded", "compact_to", "append_bound_records", "lookup_records", "lookup_payloads", "lookup_text_records", "lookup_record_runs", "replay_payloads", "replay_history", "refresh_history", "retained_at_cursor", "refresh_history_batch", "read_records", "decode_record", "lookup_text_payloads", "lookup_columns", "replay_indexed_graphs", "admit_indexed_graph", "valid_record_evidence", "valid_text_evidence", "evict_encoded_into", "evict_text_summary", "evict_text_into", "evict_records_into", "append_record_columns", "remove_record", "append_record", "replace_records", "write_frames_encoded", "advance_encoded", "read_working_into", "read_and_replay_into"),
             "working_memory": ("advance_encoded", "read_encoded_into", "read_and_replay_into"),
             "page_journal": ("write", "write_labeled", "write_encoded", "advance_encoded", "read_into", "read_cached_into",
                              "read_working_into")}
    claimed = {entry for names in owned.values() for entry in names}
    if any(entry not in owned[args.kernel] if args.kernel in owned else entry in claimed
           for entry in args.entry or ()):
        parser.error("entry does not belong to the selected kernel")
    entries: list[str] = args.entry or [{"prototypes": "fit_centers", "planning": "solve", "goal_model": "fresh", "episodes": "run", "causal": "infer", "forecasting": "score", "branching": "decide", "horizon": "run_packed" if args.provider in ("horizon:decisions", "horizon:prepared_decisions") else "run", "adaptive": "run", "residency": "replay", "page_journal": "write", "indexed_pages": "read_encoded_into", "working_memory": "advance_encoded", "decoding": "decode_many"}[args.kernel]]
    if len(set(entries)) != len(entries):
        parser.error("specify each entry once")
    calls: list[int | Fraction] = args.calls_per_batch or [1]
    if len(calls) == 1:
        calls = calls * len(entries)
    if len(calls) != len(entries) or min(calls) < 1:
        parser.error("expected a positive call count for each entry")
    host_calls = HOST_BOUNDARIES.get((args.kernel, args.provider), {})
    boundaries = tuple(host_calls)
    if args.profile_host and not boundaries:
        parser.error("--profile-host requires a provider with host-charged entries")
    profile_indices = range(len(entries), len(entries) + len(boundaries)) if args.profile_host else range(0)
    entries = [*entries, *boundaries]
    calls = [*calls, *host_calls.values()]
    others: dict[str, list[str]] = {}
    other_calls: dict[str, list[Fraction]] = {}
    for other in args.others:
        kernel, name, count = other.split(":")
        share = Fraction(count)
        if kernel == args.kernel or name in entries or any(name in group for group in others.values()) or share < 0:
            parser.error("name each other kernel's entry once, with a nonnegative call count or share such as 1/16")
        others.setdefault(kernel, []).append(name)
        if 0 < args.batches * share < 1:
            parser.error(f"increase --batches to measure at least one call to {kernel}:{name}")
        other_calls.setdefault(kernel, []).append(share)
    if args.batches < 2 or args.samples < 2:
        parser.error("use at least two batches and samples")
    return _Plan(args, entries, calls, boundaries, profile_indices, others, other_calls)


def _verify_evidence(report: dict[str, Any], plan: _Plan) -> None:
    """Bind the child timings to the requested operation, including host-charged calls."""
    args = plan.args
    if report["provider"] != args.provider or report["kernel"] != args.kernel:
        raise ValueError("wrong provider or kernel")
    entries = plan.entries + [entry for group in plan.others.values() for entry in group]
    calls = [*plan.calls, *(count for group in plan.other_calls.values() for count in group)]
    if (report["entry"] != (entries[0] if len(entries) == 1 else entries)
            or report["host_charged_entries"] != list(plan.boundaries)
            or report["calls_per_batch"] != dict(zip(entries, map(float, calls), strict=True))):
        raise ValueError("native entries or call schedule differ from request")
    cases = FIXED_STEPS_PER_BATCH.get(args.provider)
    schedule = dict(zip(entries, calls, strict=True))
    for sample in report["samples"]:
        counts = {key[6:]: value for key, value in sample.items() if key.startswith("calls_")}
        if counts.keys() != schedule.keys() or not all(
                _valid_count(count, args.batches, schedule[name]) for name, count in counts.items()):
            raise ValueError("unexpected native entry counts")
        if type(sample["crossings"]) is not int or sample["crossings"] != sum(counts.values()):
            raise ValueError("unexpected native crossing count")
        if type(sample["steps"]) is not int or sample["steps"] < args.batches:
            raise ValueError("incomplete workload")
        if cases is not None and (sample["steps"] != cases * args.batches
                                  or type(sample.get("checked_batches")) is not int
                                  or sample["checked_batches"] != 2):
            raise ValueError("fixed case count or surrounding correctness checks differ from control")
        if not math.isfinite(sample["mean_batch_ms"]) or sample["mean_batch_ms"] <= 0:
            raise ValueError("invalid batch time")


def main() -> int:
    common = argparse.ArgumentParser(add_help=False, allow_abbrev=False)
    common.add_argument("--cpu-budget", type=int, choices=(1, 5, 10), default=1,
                        help="maximum outside-Elisa CPU percent per sample (strict 1, intermediate 5, milestone 10)")
    common.add_argument("--reports", type=Path, help="new directory for raw workload reports")
    options, remaining = common.parse_known_args()
    if remaining[:1] == ["--workloads"]:
        return workloads(remaining[1:], options.cpu_budget, options.reports)
    if options.reports is not None:
        common.error("--reports requires --workloads")
    plan = _plan(common, sys.argv[1:])
    args, entries, calls, boundaries, profile_indices, others, other_calls = plan
    if os.getenv("NCA_NATIVE") == "0":
        common.error("native execution is disabled")
    os.environ["NCA_NATIVE"] = "required"
    with tempfile.TemporaryDirectory() as work:
        timed = [(instrumented(Path(work), args.kernel, entries, profile_host=args.profile_host), len(entries))]
        for kernel, names in others.items():
            timed.append((instrumented(Path(work) / kernel, kernel, names), len(names)))
            entries.extend(names)
            calls.extend(other_calls[kernel])
        clock = Clocks(timed)
        module, factory = args.provider.split(":", 1)
        provided = getattr(importlib.import_module(module), factory)()
        run, check = provided if isinstance(provided, tuple) else (provided, None)
        prepared = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        expected = FIXED_STEPS_PER_BATCH.get(args.provider)
        checked(run, check, expected)
        first_peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        for _ in range(WARMUP_BATCHES):
            _validate_steps(run(), expected)
        progress = os.environ.get("_NCA_CPU_PROGRESS")
        samples = []
        for _ in range(args.samples):
            samples.append(measure(run, check, clock, args.batches, entries, calls,
                                   profile_indices=profile_indices, expected=expected))
            if progress:
                # A timeout may interrupt the next write. Keep the previous complete samples.
                pending = Path(progress).with_suffix(".tmp")
                pending.write_text(json.dumps(samples))
                pending.replace(progress)
        unit = 1 if sys.platform == "darwin" else 1024
        growth = (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss - first_peak) * unit
        growth_ok = None if args.max_growth_bytes is None else growth <= args.max_growth_bytes
        # Trace Python allocations separately to avoid biasing the CPU samples.
        tracemalloc.start()
        run()
        _, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        status = cpu_status(samples, args.cpu_budget)
    # Publish results only after the temporary native build has been cleaned up.
    print(json.dumps(dict(provider=args.provider, kernel=args.kernel, entry=entries[0] if len(entries) == 1 else entries,
                          host_charged_entries=boundaries,
                          calls_per_batch=dict(zip(entries, map(float, calls), strict=True)),
                          samples=samples, python_peak_bytes=peak,
                          process_peak_bytes=rss * unit,
                          first_batch_peak_increase_bytes=(first_peak - prepared) * unit,
                          steady_peak_increase_bytes=growth,
                          max_growth_bytes=args.max_growth_bytes, within_growth_budget=growth_ok,
                          **status), indent=2))
    return 0 if status["within_budget"] and growth_ok is not False else 1


if __name__ == "__main__":
    raise SystemExit(main())
