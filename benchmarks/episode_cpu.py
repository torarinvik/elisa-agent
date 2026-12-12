"""Check the sustained CPU budget of a trusted synchronous native workload.

A provider named module:factory configures the session once. Its returned
callable must do all recurring preparation, execution and result handling and
return the number of steps processed. Each invocation must call the selected
native entry point the declared number of times (default one). This gate covers CPU-only workloads.
"""

from __future__ import annotations

import argparse
import ctypes
import importlib
import json
import os
import resource
import subprocess
import sys
import sysconfig
import tempfile
import time
import tracemalloc
from collections.abc import Callable
from pathlib import Path
from typing import Any

from nca import native

# Count only the actual Elisa call as native. Argument conversion, result
# construction, instrumentation and Python libraries all consume the allowance.
CLOCK = """
#include <stdint.h>
#include <time.h>
static uint64_t elapsed, calls;
static uint64_t process_ns(void) {
    struct timespec value;
    if (clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &value)) abort();
    return (uint64_t)value.tv_sec * 1000000000ULL + value.tv_nsec;
}
uint64_t episode_elapsed(void) { return elapsed; }
uint64_t episode_calls(void) { return calls; }
"""


def instrument(source: str, kernel: str, entry: str) -> str:
    marker = f"int32_t native_status = elisa_pymodule_{kernel}_{entry}("
    if source.count(marker) != 1:
        raise RuntimeError("cannot identify one native invocation in the generated binding")
    start = source.index(marker)
    end = source.index(";", start) + 1
    return (source[:start]
            + "uint64_t started = process_ns();\n    " + source[start:end]
            + "\n    elapsed += process_ns() - started; ++calls;" + source[end:]).replace(
                "#include <Python.h>", "#include <Python.h>\n" + CLOCK, 1)


def build(directory: Path, kernel: str, entry: str) -> Path:
    """Use the ordinary emitter with a timed wrapper in an isolated directory."""
    compiler = os.environ["ELISA_STAGE1"]
    runtime = os.environ["ELISA_RUNTIME_OBJ"]
    source = Path(native.__file__).with_name(kernel + ".elisa")
    obj, wrapper = directory / (kernel + ".o"), directory / "module.c"
    # pymodule-so defaults to optimized PIC. Plain object emission defaults
    # to O0, which inflates the native denominator and hides boundary costs.
    environment = dict(os.environ, ELISA_STAGE1_PIC="1")
    for mode, target in [("obj", obj), ("pymodule-c", wrapper)]:
        subprocess.run([compiler, "-O2", "-Wnever-leak=strict", "-fstrict-fp", "-emit", mode,
                        "-o", target, source], env=environment, check=True, timeout=25)
    wrapper.write_text(instrument(wrapper.read_text(), kernel, entry))
    library = directory / (kernel + sysconfig.get_config_var("EXT_SUFFIX"))
    flags = ["-bundle", "-undefined", "dynamic_lookup"] if sys.platform == "darwin" else ["-shared"]
    subprocess.run(["cc", "-O2", "-fPIC", *flags, "-I", sysconfig.get_path("include"),
                    wrapper, obj, runtime, "-ldl", "-lm", "-o", library], check=True, timeout=20)
    return library


def measure(run: Callable[[], int], clock: Any, batches: int,
            calls_per_batch: int = 1) -> dict[str, int | float]:
    before = clock.episode_elapsed()
    calls = clock.episode_calls()
    start = time.perf_counter_ns()
    cpu = time.process_time_ns()
    steps = 0
    for _ in range(batches):
        size = run()
        if type(size) is not int or size <= 0:
            raise ValueError("workload must process a positive number of steps")
        steps += size
    total = time.process_time_ns() - cpu
    wall = time.perf_counter_ns() - start
    inside = clock.episode_elapsed() - before
    crossings = clock.episode_calls() - calls
    if crossings != batches * calls_per_batch or not 0 < inside <= total:
        raise RuntimeError("missing or inconsistent native measurements")
    return dict(steps=steps, crossings=crossings, process_ns=total, native_ns=inside,
                outside_percent=100 * (total - inside) / total,
                steps_per_second=steps * 1e9 / wall, mean_batch_ms=wall / batches / 1e6)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("provider", help="installed module:factory")
    parser.add_argument("--kernel", choices=("episodes", "planning"), default="episodes")
    parser.add_argument("--entry", choices=("solve", "pareto", "join", "install", "scoped", "ordered_solve", "ordered_pareto"), help="planning operation")
    parser.add_argument("--batches", type=int, default=32)
    parser.add_argument("--calls-per-batch", type=int, default=1)
    parser.add_argument("--samples", type=int, default=5)
    args = parser.parse_args()
    if args.entry and args.kernel != "planning":
        parser.error("--entry requires the planning kernel")
    entry = (args.entry or "solve") if args.kernel == "planning" else "run"
    if args.calls_per_batch < 1:
        parser.error("expected a positive number of calls")
    if args.batches < 2 or args.samples < 2:
        parser.error("use at least two batches and samples")
    if os.getenv("NCA_NATIVE") == "0":
        parser.error("native execution is disabled")
    os.environ["NCA_NATIVE"] = "required"
    with tempfile.TemporaryDirectory() as work:
        library = build(Path(work), args.kernel, entry)
        native.__path__.insert(0, work)
        extension = native.load(args.kernel)
        if extension is None or Path(extension.__file__ or "").resolve() != library.resolve():
            raise RuntimeError("workload is not using the instrumented module")
        clock = ctypes.CDLL(str(library))
        clock.episode_elapsed.restype = clock.episode_calls.restype = ctypes.c_uint64
        module, factory = args.provider.split(":", 1)
        run = getattr(importlib.import_module(module), factory)()
        run()
        samples = [measure(run, clock, args.batches, args.calls_per_batch)
                   for _ in range(args.samples)]
        # Trace Python allocations separately to avoid biasing the CPU samples.
        tracemalloc.start()
        run()
        _, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        compliant = all(sample["outside_percent"] <= 1.0 for sample in samples)
        print(json.dumps(dict(provider=args.provider, kernel=args.kernel, entry=entry, samples=samples, python_peak_bytes=peak,
                              process_peak_bytes=rss if sys.platform == "darwin" else rss * 1024,
                              within_budget=compliant), indent=2))
        return 0 if compliant else 1


if __name__ == "__main__":
    raise SystemExit(main())
