"""Check the sustained CPU budget of a trusted synchronous episode workload.

A provider named module:factory configures the session once. Its returned
callable must do all recurring preparation, execution and result handling and
return the number of steps processed. Each invocation must call Session.run
or Stream.run exactly once. This gate covers CPU-only native episodes.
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


def instrument(source: str) -> str:
    marker = "int32_t native_status = elisa_pymodule_episodes_run("
    if source.count(marker) != 1:
        raise RuntimeError("cannot identify one episode invocation in the generated binding")
    start = source.index(marker)
    end = source.index(";", start) + 1
    return (source[:start]
            + "uint64_t started = process_ns();\n    " + source[start:end]
            + "\n    elapsed += process_ns() - started; ++calls;" + source[end:]).replace(
                "#include <Python.h>", "#include <Python.h>\n" + CLOCK, 1)


def build(directory: Path) -> Path:
    """Use the ordinary emitter with a timed wrapper in an isolated directory."""
    compiler = os.environ["ELISA_STAGE1"]
    runtime = os.environ["ELISA_RUNTIME_OBJ"]
    source = Path(native.__file__).with_name("episodes.elisa")
    obj, wrapper = directory / "episodes.o", directory / "module.c"
    for mode, target in [("obj", obj), ("pymodule-c", wrapper)]:
        subprocess.run([compiler, "-Wnever-leak=strict", "-fstrict-fp", "-emit", mode,
                        "-o", target, source], check=True, timeout=25)
    wrapper.write_text(instrument(wrapper.read_text()))
    library = directory / ("episodes" + sysconfig.get_config_var("EXT_SUFFIX"))
    flags = ["-bundle", "-undefined", "dynamic_lookup"] if sys.platform == "darwin" else ["-shared"]
    subprocess.run(["cc", "-O2", "-fPIC", *flags, "-I", sysconfig.get_path("include"),
                    wrapper, obj, runtime, "-ldl", "-lm", "-o", library], check=True, timeout=20)
    return library


def measure(run: Callable[[], int], clock: Any, batches: int) -> dict[str, int | float]:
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
    if crossings != batches or not 0 < inside <= total:
        raise RuntimeError("missing or inconsistent native measurements")
    return dict(steps=steps, crossings=crossings, process_ns=total, native_ns=inside,
                outside_percent=100 * (total - inside) / total,
                steps_per_second=steps * 1e9 / wall, mean_batch_ms=wall / batches / 1e6)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("provider", help="installed module:factory")
    parser.add_argument("--batches", type=int, default=32)
    parser.add_argument("--samples", type=int, default=5)
    args = parser.parse_args()
    if args.batches < 2 or args.samples < 2:
        parser.error("use at least two batches and samples")
    if os.getenv("NCA_NATIVE") == "0":
        parser.error("native execution is disabled")
    os.environ["NCA_NATIVE"] = "required"
    with tempfile.TemporaryDirectory() as work:
        library = build(Path(work))
        native.__path__.insert(0, work)
        extension = native.load("episodes")
        if extension is None or Path(extension.__file__ or "").resolve() != library.resolve():
            raise RuntimeError("workload is not using the instrumented module")
        clock = ctypes.CDLL(str(library))
        clock.episode_elapsed.restype = clock.episode_calls.restype = ctypes.c_uint64
        module, factory = args.provider.split(":", 1)
        run = getattr(importlib.import_module(module), factory)()
        run()
        samples = [measure(run, clock, args.batches) for _ in range(args.samples)]
        # Trace Python allocations separately to avoid biasing the CPU samples.
        tracemalloc.start()
        run()
        _, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        compliant = all(sample["outside_percent"] <= 1.0 for sample in samples)
        print(json.dumps(dict(provider=args.provider, samples=samples, python_peak_bytes=peak,
                              process_peak_bytes=rss if sys.platform == "darwin" else rss * 1024,
                              within_budget=compliant), indent=2))
        return 0 if compliant else 1


if __name__ == "__main__":
    raise SystemExit(main())
