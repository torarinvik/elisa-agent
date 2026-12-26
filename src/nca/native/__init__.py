"""Optional native kernels, written in Elisa and built as CPython extensions.

Each ``<name>.elisa`` here exports a Python module ``nca.native.<name>``.
Independently installed packages keep their own kernels beside their code.
Numerical accelerators have Python references. Native episodes require the
compiled binding. Build extensions with the Elisa self-hosted compiler for
the running interpreter:

    make -C src/nca/native/building
    uv run python -m nca.native

The first command compiles the program ``elisa-agent-build``, which builds native
code and which the second one runs. Both use ``elisac-stage1`` from ``PATH`` or
``ELISA_STAGE1``, and the second also takes ``--compiler``. It builds what
changed since the last build, or everything with ``--rebuild``, and as many
kernels at once as half the machine's cores, or as ``--jobs`` says. The compiler
keeps its objects beside the products, in ``__pycache__/objects``, and takes one from
there where an edit changed nothing of a kernel's own code. Kernels include
shared learning algorithms from Elisa Learn's Elisa sources: name their folder
(``src`` of an Elisa Learn checkout or source distribution) with ``--learn`` or
``ELISA_LEARN_SOURCES``.
The kernel ``old_stores``, which imports memory stores of the earlier format, links with
the system's SQLite library.
``NCA_NATIVE=0`` disables the kernels at run time.
``NCA_NATIVE=required`` requires every requested module to be a compiled
extension. The default (``1``) permits missing kernels for reference runs.

Kernels that run expert libraries keep up to 64 of them open between calls;
``keep_libraries`` changes the limit.
"""

from __future__ import annotations

import importlib
import importlib.machinery
import importlib.util
import os
import shlex
import subprocess
import sys
from pathlib import Path
from types import ModuleType
from typing import Any

COMPILER, RUNTIME, LEARN_SOURCES = "ELISA_STAGE1", "ELISA_RUNTIME_OBJ", "ELISA_LEARN_SOURCES"
ABI = Path(__file__).with_name("abi")
"""The folder of `expert_abi.elisa`, which experts and kernels include for the slot calls of ABI version 3."""
PUBLIC = Path(__file__).with_name("public")
"""The folder of Elisa sources that packages compile into programs of their own."""


BUILDER = Path(__file__).with_name("elisa-agent-build")
"""The program that builds native code, once ``building/Makefile`` has made it from the sources beside it."""


def _builder() -> str:
    if not BUILDER.is_file():
        folder = shlex.quote(str(BUILDER.with_name("building")))
        raise RuntimeError("the program that builds native code is missing. This makes it, with elisac-stage1 on PATH or "
                           f"in {COMPILER}:\n\n    make -C {folder}\n")
    return str(BUILDER)


def _shown(what: str, *words: str) -> list[str]:
    done = subprocess.run([_builder(), "--show", what, *words], capture_output=True, text=True, check=False)
    if done.returncode:
        raise ValueError(done.stderr.strip().removeprefix("error: "))
    return done.stdout.splitlines()


def _run_builder(*words: str) -> None:
    done = subprocess.run([_builder(), *words], check=False)
    if done.returncode == _REFUSED:
        raise ValueError("the build was refused for the reason above")
    done.check_returncode()


_REFUSED = 2
"""The status of a builder that was asked for what it does not do."""


def toolchain(chosen: Path | None = None) -> dict[str, str]:
    """The compiler and its run-time object under ``ELISA_STAGE1`` and ``ELISA_RUNTIME_OBJ``, without those not found.

    Names in the environment go first, then ``elisac-stage1`` on ``PATH`` and the object that was installed with the
    compiler: beside it, or in the compiler's own folder or the bundle that its launcher belongs to. ``chosen`` is a
    compiler that goes before all of these.
    """
    told = _shown("tools", *([] if chosen is None else ["--compiler", str(chosen)]))
    return dict(line.split("=", 1) for line in told)


def tools() -> tuple[Path, Path]:
    """The compiler and its run-time object, for a program that cannot do without them."""
    found = toolchain()
    if COMPILER not in found:
        raise RuntimeError(f"no Elisa compiler: put elisac-stage1 on PATH or set {COMPILER}")
    if RUNTIME not in found:
        raise RuntimeError(f"no run-time object beside {found[COMPILER]}: set {RUNTIME}")
    return Path(found[COMPILER]), Path(found[RUNTIME])


def compile_flags(learn: Path | None = None, package: str | None = None) -> tuple[str, ...]:
    """Flags every core kernel and native test program is compiled with.

    ``learn`` (default: ``ELISA_LEARN_SOURCES``) is Elisa Learn's source
    folder, searched for the includes a kernel does not find beside itself.
    With ``package``, an installed one, the flags also find the sources of the
    packages that its distribution requires, by their names:
    ``include "hypothetical_parts/native/part.elisa"``. On a Mac they then name
    the system's library that Elisa Learn's large matrix products go to.
    """
    asked = [] if package is None else ["--python", sys.executable, "--package", package]
    return tuple(_shown("flags", *_learn_words(learn), *asked))


def _learn_words(learn: Path | None) -> list[str]:
    return [] if learn is None else ["--learn", str(learn)]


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
    _run_builder("--compiler", str(compiler), "--python", sys.executable, *_learn_words(learn),
                 *(f"--source={source}" for source in sources))


def build_expert(compiler: Path, source: Path, runtime: Path, output: Path,
                 learn: Path | None = None) -> None:
    """Build a standalone POSIX expert library without linking CPython.

    The expert is optimized, which also leaves only its exported entry points global: the
    standard-library definitions it includes stay private beside the runtime object's.
    """
    _run_builder("--compiler", str(compiler), "--expert", str(source), "--runtime", str(runtime),
                 "--output", str(output), *_learn_words(learn))


def main() -> None:
    """Become the program that builds native code, for this interpreter unless the line names another one."""
    try:
        builder = _builder()
    except RuntimeError as error:
        raise SystemExit(f"error: {error}") from None
    os.execv(builder, [builder, "--python", sys.executable, *sys.argv[1:]])
