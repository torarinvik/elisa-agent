"""Optional native kernels, written in Elisa and built as CPython extensions.

Each ``<name>.elisa`` here exports a Python module ``nca.native.<name>``.
Independently installed packages keep their own kernels beside their code.
Numerical accelerators have Python references. Native episodes require the
compiled binding. Build extensions with the Elisa self-hosted compiler for
the running interpreter:

    uv run python -m nca.native

which uses ``elisac-stage1`` from ``PATH`` (or ``--compiler``, or
``ELISA_STAGE1``). Kernels include shared learning algorithms from Elisa
Learn's Elisa sources: name their folder (``src`` of an Elisa Learn checkout
or source distribution) with ``--learn`` or ``ELISA_LEARN_SOURCES``.
The kernel ``old_stores``, which imports memory stores of the earlier format, links with
the system's SQLite library.
``NCA_NATIVE=0`` disables the kernels at run time.
``NCA_NATIVE=required`` requires every requested module to be a compiled
extension. The default (``1``) permits missing kernels for reference runs.

Kernels that run expert libraries keep up to 64 of them open between calls;
``keep_libraries`` changes the limit.
"""

from __future__ import annotations

import argparse
import importlib
import importlib.machinery
import importlib.util
import os
import re
import shutil
import subprocess
import sys
import sysconfig
import tempfile
from contextlib import ExitStack
from pathlib import Path
from types import ModuleType
from typing import Any

COMPILER, RUNTIME, LEARN_SOURCES = "ELISA_STAGE1", "ELISA_RUNTIME_OBJ", "ELISA_LEARN_SOURCES"
LEARN_INTERFACES = (
    "estimation/centered_fit.elisa",
    "estimation/confidence/binomial.elisa",
    "estimation/confidence/poisson_binomial.elisa",
    "estimation/confidence/probability.elisa",
    "estimation/exact_sum.elisa",
    "estimation/least_squares.elisa",
    "estimation/linear.elisa",
    "estimation/log_mixture.elisa",
    "estimation/log_weights.elisa",
    "estimation/partitions.elisa",
    "estimation/polynomial.elisa",
    "estimation/prototypes.elisa",
    "estimation/similarity.elisa",
    "estimation/softmax.elisa",
    "estimation/temperature.elisa",
)
_SQLITE_KERNELS = frozenset((Path(__file__).with_name("old_stores.elisa").resolve(),))


ABI = Path(__file__).with_name("abi")
"""The folder of `expert_abi.elisa`, which experts and kernels include for the slot calls of ABI version 3."""
PUBLIC = Path(__file__).with_name("public")
"""The folder of Elisa sources that packages compile into programs of their own."""


def toolchain(chosen: Path | None = None) -> dict[str, str]:
    """The compiler and its run-time object under ``ELISA_STAGE1`` and ``ELISA_RUNTIME_OBJ``, without those not found.

    Names in the environment go first, then ``elisac-stage1`` on ``PATH`` and the object that was installed with the
    compiler: beside it, or in the compiler's own folder or the bundle that its launcher belongs to. ``chosen`` is a
    compiler that goes before all of these.
    """
    found = {name: os.environ[name] for name in (COMPILER, RUNTIME) if os.environ.get(name)}
    if chosen is not None:
        found[COMPILER] = str(chosen)
    compiler = found.get(COMPILER) or shutil.which("elisac-stage1")
    if compiler is None:
        return found
    folder = Path(compiler).absolute().parent
    places = (folder, folder.parent / "build/runtime", folder.parent / "lang/bundled/compiler/build/runtime")
    installed = [str(place / "elisacore_runtime.o") for place in places if (place / "elisacore_runtime.o").is_file()]
    return {COMPILER: compiler, **({RUNTIME: installed[0]} if installed else {}), **found}


def tools() -> tuple[Path, Path]:
    """The compiler and its run-time object, for a program that cannot do without them."""
    found = toolchain()
    if COMPILER not in found:
        raise RuntimeError(f"no Elisa compiler: put elisac-stage1 on PATH or set {COMPILER}")
    if RUNTIME not in found:
        raise RuntimeError(f"no run-time object beside {found[COMPILER]}: set {RUNTIME}")
    return Path(found[COMPILER]), Path(found[RUNTIME])


def compile_flags(learn: Path | None = None) -> tuple[str, ...]:
    """Flags every core kernel and native test program is compiled with.

    ``learn`` (default: ``ELISA_LEARN_SOURCES``) is Elisa Learn's source
    folder, searched for the includes a kernel does not find beside itself.
    """
    folder = learn or os.environ.get(LEARN_SOURCES)
    if folder:
        missing = [name for name in LEARN_INTERFACES if not Path(folder, name).is_file()]
        if missing:
            raise ValueError(f"Incomplete Elisa Learn source folder {folder}, missing {', '.join(missing)}")
    return ("-Wnever-leak=strict", "-fstrict-fp", "-I", str(ABI), "-I", str(PUBLIC),
            *(("-I", str(Path(folder).resolve())) if folder else ()))


def object_environment() -> dict[str, str]:
    """The environment in which the compiler emits an object that every system's linker takes into a shared library
    or a program. Linux loads both wherever there is room, so their code must not hold fixed addresses."""
    return dict(os.environ, ELISA_STAGE1_PIC="1")


def library_path(library: Path) -> bytes:
    """The absolute file-system path of a native library, ended by a NUL, as kernels that open libraries read it."""
    path = os.fsencode(os.path.abspath(library))
    if b"\0" in path:
        raise ValueError("native library paths must not contain NUL")
    return path + b"\0"


def load(name: str, package: str = __name__) -> ModuleType | None:
    """Load a kernel, preserving failures inside installed modules in every enabled mode."""
    mode = os.environ.get("NCA_NATIVE", "1")
    if mode == "0":
        return None
    if mode not in ("1", "required"):
        raise ValueError("NCA_NATIVE must be 0, 1 or required")
    qualified = f"{package}.{name}"
    try:
        module = sys.modules.get(qualified) or importlib.import_module(qualified)
    except ModuleNotFoundError as error:
        if mode == "required" or error.name != qualified:
            raise
        return None
    spec = getattr(module, "__spec__", None)
    if spec is not None and spec.origin is None and spec.submodule_search_locations is not None:
        # The folder of a kernel's sources, which Python takes for a package where the kernel is not built.
        if mode == "required":
            raise ModuleNotFoundError(f"No module named {qualified!r}", name=qualified)
        return None
    if mode == "required" and not isinstance(getattr(module.__spec__, "loader", None),
                                             importlib.machinery.ExtensionFileLoader):
        raise ImportError(f"{qualified} is not a compiled extension")
    return module


def required(name: str, package: str = __name__) -> Any:
    """A kernel that its caller cannot do without: where it is not compiled, the error says how to build it."""
    module = load(name, package)
    if module is None:
        raise RuntimeError(f"this needs the native kernel {package}.{name}: build it with "
                           f"`python -m nca.native {package}.{name}`, and do not set NCA_NATIVE=0")
    return module


def keep_libraries(limit: int, kernel: str = "episodes") -> int:
    """Keep at most ``limit`` expert libraries open between a kernel's calls, closing the least recently used now,
    and return how many are open. A library opens on its first use; nought closes each when its call ends. A file
    replaced at an open library's path is run only once that library has closed."""
    if type(limit) is not int or limit < 0:
        raise ValueError("the libraries kept open are a nonnegative count")
    module = load(kernel)
    if module is None or not hasattr(module, "keep_libraries"):
        raise RuntimeError(f"keeping libraries open requires a compiled {kernel} extension that runs them")
    return module.keep_libraries(limit)


def build(compiler: Path, sources: list[Path], learn: Path | None = None) -> None:
    """Build strict-FP Elisa extensions beside their entry sources.

    Reference equivalence and conservative error accounting require ordinary
    division, including subnormal denominators, without reciprocal relaxation.
    """
    suffix = sysconfig.get_config_var("EXT_SUFFIX")
    environment = dict(os.environ, PYTHON_BIN=sys.executable)
    flags = compile_flags(learn)
    # Stage beside each destination so replacement stays on one filesystem.
    # A compiler failure must leave the entire installed kernel set intact.
    with ExitStack() as staging:
        pending = []
        for source in sources:
            out = source.with_suffix(suffix)
            directory = staging.enter_context(tempfile.TemporaryDirectory(dir=out.parent))
            candidate = Path(directory) / out.name
            subprocess.run([str(compiler), *link_flags(source), *flags,
                            "-emit", "pymodule-so", "-o", str(candidate), str(source)],
                           check=True, env=environment)
            if not candidate.is_file():
                raise FileNotFoundError(f"Compiler produced no extension for {source}")
            pending.append((candidate, out))
            stub = candidate.parent / source.with_suffix(".pyi").name
            if stub.is_file():
                pending.append((stub, source.with_suffix(".pyi")))
        for candidate, out in pending:
            candidate.replace(out)


def link_flags(source: Path) -> tuple[str, ...]:
    """Platform library dependencies of core kernels."""
    if source.resolve() in _SQLITE_KERNELS:
        return ("-l", "sqlite3")
    return ()


def build_expert(compiler: Path, source: Path, runtime: Path, output: Path,
                 learn: Path | None = None) -> None:
    """Build a standalone POSIX expert library without linking CPython.

    The expert is optimized, which also leaves only its exported entry points global: the
    standard-library definitions it includes stay private beside the runtime object's.
    """
    with ExitStack() as staging:
        _stage_expert(staging, compiler, source, runtime, output, learn).replace(output)


def _stage_expert(staging: ExitStack, compiler: Path, source: Path, runtime: Path,
                  output: Path, learn: Path | None) -> Path:
    if output.suffix not in {".so", ".dylib"}:
        raise ValueError("expected a .so or .dylib output")
    if output.resolve() in {path.resolve() for path in (source, compiler, runtime)}:
        raise ValueError("expert output must be distinct from its inputs")
    directory = staging.enter_context(tempfile.TemporaryDirectory(dir=output.parent))
    obj = Path(directory) / "expert.o"
    library = Path(directory) / output.name
    subprocess.run([str(compiler), *compile_flags(learn), "-O2", "-emit", "obj",
                    "-o", str(obj), str(source)], check=True, env=object_environment())
    flags = (["-dynamiclib", "-install_name", f"@rpath/{output.name}"]
             if sys.platform == "darwin" else ["-shared", "-Wl,-z,defs"])
    subprocess.run(["cc", *flags, str(obj), str(runtime), "-ldl", "-lm", "-o", str(library)],
                   check=True)
    if not library.is_file():
        raise FileNotFoundError(f"Linker produced no library for {source}")
    return library


_KERNEL = re.compile(r"^export pymodule \w+:", re.MULTILINE)
_EXPERT = re.compile(r"^export fn (nca_step_v[123]|nca_fit_v1)\(", re.MULTILINE)


def role(source: Path) -> str | None:
    """What a package's Elisa source builds: ``"kernel"`` for a Python extension (it exports a pymodule),
    ``"expert"`` for a standalone expert library (it exports ``nca_step_v1``, ``nca_step_v2`` or ``nca_step_v3``, or
    is a learner exporting ``nca_fit_v1``), and
    ``None`` for a part that other sources include."""
    text = source.read_text(encoding="utf-8")
    if _KERNEL.search(text):
        return "kernel"
    return "expert" if _EXPERT.search(text) else None


def main() -> None:
    parser = argparse.ArgumentParser(description="Build the native kernels.")
    parser.add_argument("--compiler", type=Path,
                        help=f"the Elisa stage1 compiler (default: {COMPILER}, or elisac-stage1 on PATH)")
    parser.add_argument("names", nargs="*",
                        help="kernels by name or package path (default: all except old_stores, which needs SQLite)")
    parser.add_argument("--package", action="append", dest="packages",
                        help="installed package whose kernels and standalone experts to build, each expert "
                             "beside its source (repeatable; default: nca.native)")
    parser.add_argument("--expert", type=Path, help="standalone expert source")
    parser.add_argument("--runtime", type=Path, help="matching Elisa runtime object for standalone experts (default: "
                             f"{RUNTIME}, or the one installed with the compiler)")
    parser.add_argument("--output", type=Path, help="standalone shared library path")
    parser.add_argument("--learn", type=Path,
                        help=f"Elisa Learn's Elisa source folder (default: {LEARN_SOURCES})")
    args = parser.parse_args()
    found = toolchain(args.compiler)
    args.compiler = args.compiler or (Path(found[COMPILER]) if COMPILER in found else None)
    args.runtime = args.runtime or (Path(found[RUNTIME]) if RUNTIME in found else None)
    if args.compiler is None:
        parser.error("no compiler: install elisac-stage1, pass --compiler or set ELISA_STAGE1")
    if args.expert is not None:
        if args.names or args.packages or args.output is None or args.runtime is None:
            parser.error("--expert needs --output and --runtime and takes no kernel selectors")
        build_expert(args.compiler, args.expert, args.runtime, args.output, args.learn)
        return
    if args.output is not None:
        parser.error("--output requires --expert")
    sources: dict[Path, str] = {}
    for name in args.packages or [__name__]:
        try:
            spec = importlib.util.find_spec(name)
        except ModuleNotFoundError:
            spec = None
        if spec is None or spec.submodule_search_locations is None:
            parser.error(f"{name!r} is not an installed Python package")
        for location in spec.submodule_search_locations:
            root = Path(location)
            for source in root.rglob("*.elisa"):
                if role(source) is not None:
                    relative = ".".join(source.relative_to(root).with_suffix("").parts)
                    sources[source] = f"{name}.{relative}"
    if args.names:
        requested = set(args.names)
        selected = []
        missing = requested.copy()
        for source, name in sources.items():
            aliases = {source.stem, name, name.removeprefix("nca.")}
            if requested.intersection(aliases):
                selected.append(source)
                missing.difference_update(aliases)
        if missing:
            parser.error(f"unknown kernels: {', '.join(sorted(missing))}")
    else:
        selected = [source for source in sources if source.resolve() not in _SQLITE_KERNELS]
    experts = sorted(source for source in selected if role(source) == "expert")
    if experts and args.runtime is None:
        parser.error("building standalone experts needs --runtime or ELISA_RUNTIME_OBJ")
    kernels = sorted(source for source in selected if role(source) == "kernel")
    with ExitStack() as staging:
        pending = []
        for source in experts:
            output = source.with_suffix(".so")
            library = _stage_expert(staging, args.compiler, source, args.runtime, output, args.learn)
            pending.append((library, output))
        build(args.compiler, kernels, args.learn)
        for library, output in pending:
            library.replace(output)
