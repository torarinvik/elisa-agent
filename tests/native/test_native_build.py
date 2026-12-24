"""Building and loading native code. The build program finds optional packages without a fixed catalog."""

import os
import re
import signal
import subprocess
import sys
import sysconfig
from collections.abc import Callable, Iterator
from pathlib import Path

import pytest
from without_kernel import without_kernel

from nca import native
from nca.learning.apprentice import Apprentice
from nca.learning.exchange import Proposed, least_met
from nca.learning.gaze import Gaze
from nca.learning.learned import Decisions, LearnedModel, LearnedProgram, LibraryKernel
from nca.learning.relevance import Relevance
from nca.learning.rounds import doubling_rounds, first_of
from nca.learning.signs import Signed
from nca.learning.state_machine import Machine
from nca.learning.takeover import merge_choices, merge_states, practise, teach


RUNTIME = "runtime.o"
FAILING = "fails.elisa"
COMPILER = f"""#!/bin/sh
# Notes its words and what it finds changed, and writes what a compiler would.
[ -n "$PYTHON_BIN$ELISA_STAGE1_PIC" ] && printf 'python=%s pic=%s\\n' "$PYTHON_BIN" "$ELISA_STAGE1_PIC" >> "$NOTED"
printf '%s\\n' "$@" --- >> "$NOTED"
while [ $# -gt 1 ]; do [ "$1" = -o ] && product=$2; shift; done
printf replacement > "$product"
name=$(basename "$1")
case "$product" in *.o) exit 0 ;; esac
[ "$name" = {FAILING} ] && exit 3
[ "$name" = slow.elisa ] && echo started && exec sleep 30
printf stub > "$(dirname "$product")/${{name%.elisa}}.pyi"
"""
LINKER = """#!/bin/sh
printf '%s\\n' cc "$@" --- >> "$NOTED"
while [ $# -gt 1 ]; do shift; done
[ "$(basename "$1")" = fails.so ] && exit 4
printf library > "$1"
"""
SUFFIX = sysconfig.get_config_var("EXT_SUFFIX")


class Workshop:
    """The build program with a compiler and a linker that only note what they are asked, and a package to build."""

    def __init__(self, folder: Path) -> None:
        self.package = folder / "hypothetical_parts"
        (self.package / "experts").mkdir(parents=True)
        (self.package / "__init__.py").write_text('"""Hypothetical plugin."""\n')
        self.noted = folder / "noted"
        self.compiler, self.runtime = folder / "tools/compiler", folder / "tools" / RUNTIME
        self.compiler.parent.mkdir()
        self.runtime.touch()
        for program, text in ((self.compiler, COMPILER), (self.compiler.with_name("cc"), LINKER)):
            program.write_text(text)
            program.chmod(0o755)
        kept = {name: value for name, value in os.environ.items() if not name.startswith("ELISA_") and name != "PYTHON_BIN"}
        self.environment = kept | {"NOTED": str(self.noted), "PATH": f"{self.compiler.parent}:{os.environ['PATH']}",
                                   "PYTHONPATH": f"{folder}:{Path(native.__file__).parents[2]}"}

    def source(self, name: str, text: str) -> Path:
        path = self.package / name
        path.write_text(text)
        return path

    def run(self, *words: str) -> subprocess.CompletedProcess[str]:
        """What the command answers. The compiler is named unless the words show something else."""
        self.noted.write_text("")
        return subprocess.run([sys.executable, "-m", "nca.native", "--compiler", str(self.compiler), *words],
                              env=self.environment, capture_output=True, text=True, timeout=60, check=False)

    def calls(self) -> list[list[str]]:
        return [call.split("\n") for call in self.noted.read_text().split("\n---\n") if call]

    def built(self) -> list[str]:
        """The sources compiled, in the order of their compilation."""
        return [Path(call[-1]).name for call in self.calls() if "cc" not in call]

    def files(self) -> dict[str, bytes]:
        return {str(path.relative_to(self.package)): path.read_bytes() for path in self.package.rglob("*") if path.is_file()}


KERNEL = "# kernel fixture\nexport pymodule {}:\n    fn run\n"
EXPERT = "export fn nca_step_v{}(\n"


@pytest.fixture
def workshop(tmp_path: Path) -> Workshop:
    if not native.BUILDER.is_file():
        pytest.skip("needs the program that builds native code: make -C src/nca/native/building")
    return Workshop(tmp_path)


def test_builder_finds_kernels_in_an_independently_installed_package(workshop: Workshop) -> None:
    first = workshop.source("first.elisa", KERNEL.format("first"))
    workshop.source("second.elisa", KERNEL.format("second"))
    package = ("--package", "hypothetical_parts")
    for name in ("first", "hypothetical_parts.first"):
        assert workshop.run(*package, name).returncode == 0
        assert workshop.built() == ["first.elisa"]
    assert first.with_suffix(SUFFIX).read_bytes() == b"replacement" and first.with_suffix(".pyi").read_bytes() == b"stub"
    before = workshop.files()
    refused = workshop.run(*package, "first", "missing", "absent")
    assert refused.returncode == 2 and refused.stderr.endswith("error: unknown kernels: absent, missing\n")
    refused = workshop.run("--package", "hypothetical_missing_package")
    assert refused.returncode == 2 and "'hypothetical_missing_package' is not an installed Python package" in refused.stderr
    assert workshop.calls() == [] and workshop.files() == before


def test_builder_builds_kernels_and_experts_and_skips_included_parts(workshop: Workshop) -> None:
    workshop.source("kernel.elisa", 'include "./part.elisa"\n\nexport pymodule kernel:\n    fn run\n')
    workshop.source("part.elisa", "# export pymodule part:\ndef run() -> i64:\n    0\n")
    for name, export in (("answer", "nca_step_v1"), ("join", "nca_step_v2"), ("table", "nca_fit_v1")):
        workshop.source(f"experts/{name}.elisa", f"# expert fixture\nexport fn {export}(input: view[u8]) -> i64 = answer\n")
    workshop.source("experts/other.elisa", "export fn nca_step_v4(input: view[u8]) -> i64 = answer\n")
    before = workshop.files().keys()
    assert workshop.run("--runtime", str(workshop.runtime), "--package", "hypothetical_parts").returncode == 0
    assert workshop.built() == ["answer.elisa", "join.elisa", "table.elisa", "kernel.elisa"]
    assert workshop.files().keys() - before == {
        "experts/answer.so", "experts/join.so", "experts/table.so", f"kernel{SUFFIX}", "kernel.pyi"}
    # The run-time object that stands beside the compiler is another one's name, so none is found.
    refused = workshop.run("--package", "hypothetical_parts", "answer")
    assert refused.returncode == 2 and "building standalone experts needs --runtime" in refused.stderr


@pytest.mark.parametrize(("fixture", "status"), [(KERNEL, 3), (EXPERT, 4)])
def test_a_failed_build_leaves_everything_that_was_installed(workshop: Workshop, fixture: str, status: int) -> None:
    workshop.source("first.elisa", EXPERT.format(1))
    workshop.source("second.elisa", KERNEL.format("second"))
    assert workshop.run("--runtime", str(workshop.runtime), "--package", "hypothetical_parts").returncode == 0
    # The compiler refuses a kernel of this name, and the linker the library of an expert.
    workshop.source(FAILING, fixture.format(1))
    for name in ("first.so", f"second{SUFFIX}", "second.pyi"):
        (workshop.package / name).write_bytes(b"installed")
    before = workshop.files()
    failed = workshop.run("--runtime", str(workshop.runtime), "--package", "hypothetical_parts")
    assert failed.returncode == 1 and f"ended with status {status} in building {workshop.package / FAILING}" in failed.stderr
    assert workshop.files() == before and {path.name for path in workshop.package.iterdir() if path.is_dir()} == {"experts"}


@pytest.mark.parametrize("request_to_stop", [signal.SIGINT, signal.SIGTERM])
def test_a_build_that_is_stopped_stops_its_compiler_and_leaves_nothing(workshop: Workshop, request_to_stop: signal.Signals) -> None:
    workshop.source("slow.elisa", KERNEL.format("slow"))
    before = set(workshop.package.iterdir())
    words = ("--compiler", str(workshop.compiler), "--package", "hypothetical_parts")
    with subprocess.Popen([sys.executable, "-m", "nca.native", *words], env=workshop.environment,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as build:
        assert build.stdout is not None and build.stdout.readline() == "started\n"
        build.send_signal(request_to_stop)
        # Its output ends once the compiler, which shares it, has ended too.
        _, told = build.communicate(timeout=20)
    assert build.returncode == 128 + request_to_stop and "error: stopped in building" in told
    assert set(workshop.package.iterdir()) == before


def test_every_build_is_strict_and_names_its_python(workshop: Workshop, tmp_path: Path) -> None:
    source = workshop.source("kernel.elisa", KERNEL.format("kernel"))
    assert workshop.run("--package", "hypothetical_parts").returncode == 0
    call, = workshop.calls()
    assert call[0] == f"python={sys.executable} pic=" and call[-1] == str(source)
    assert call[1:7] == ["-Wnever-leak=strict", "-fstrict-fp", "-I", str(native.ABI), "-I", str(native.PUBLIC)]
    assert call[7:10] == ["-emit", "pymodule-so", "-o"] and Path(call[10]).name == f"kernel{SUFFIX}"


def test_an_expert_is_compiled_for_a_shared_library_with_the_learn_that_was_chosen(workshop: Workshop, tmp_path: Path) -> None:
    learn, output = learn_sources(tmp_path), tmp_path / "expert.so"
    workshop.environment[native.LEARN_SOURCES] = str(tmp_path / "obsolete")
    words = ("--expert", "expert.elisa", "--runtime", str(workshop.runtime), "--output", str(output))
    assert workshop.run(*words, "--learn", str(learn)).returncode == 0
    compiled, linked = workshop.calls()
    # Without position-independent code, Linux on x86-64 refuses to link the object into a shared library.
    assert compiled[0] == "python= pic=1" and "-O2" in compiled and compiled[compiled.index("-emit") + 1] == "obj"
    assert [compiled[i + 1] for i, word in enumerate(compiled) if word == "-I"] == [
        str(native.ABI), str(native.PUBLIC), str(learn.resolve())]
    assert linked[0] == "cc" and str(workshop.runtime) in linked and output.read_bytes() == b"library"
    refused = workshop.run(*words)
    assert refused.returncode == 2 and "Incomplete Elisa Learn source folder" in refused.stderr
    assert output.read_bytes() == b"library"


@pytest.mark.parametrize(("words", "reason"), [
    (("--output", "expert.so"), "--output requires --expert"),
    (("--expert", "expert.elisa", "--runtime", "r.o"), "--expert needs --output and --runtime"),
    (("--expert", "expert.elisa", "--runtime", "r.o", "--output", "a.so", "first"), "takes no kernel selectors"),
    (("--expert", "expert.elisa", "--runtime", "r.o", "--output", "a.txt"), "expected a .so or .dylib output"),
    (("--expert", "a.so", "--runtime", "r.o", "--output", "a.so"), "output must be distinct from its inputs"),
    (("--absent",), "takes no such argument"), (("--pack", "hypothetical_parts"), "takes no such argument"), (("--expert",), "lacks an argument"),
])
def test_a_line_that_asks_for_no_build_is_refused(workshop: Workshop, words: tuple[str, ...], reason: str) -> None:
    refused = workshop.run(*words)
    assert refused.returncode == 2 and reason in refused.stderr and workshop.calls() == []


def test_the_import_of_old_stores_requires_explicit_selection(workshop: Workshop, tmp_path: Path) -> None:
    core = tmp_path / "core/nca/native"
    (core / "building").mkdir(parents=True)
    for folder in (core.parent, core):
        (folder / "__init__.py").touch()
    for name in ("indexed_pages", "old_stores"):
        (core / f"{name}.elisa").write_text(KERNEL.format(name))
    builder = core / native.BUILDER.name
    builder.write_bytes(native.BUILDER.read_bytes())
    builder.chmod(0o755)
    environment = workshop.environment | {"PYTHONPATH": str(tmp_path / "core")}
    for names, built, links in (((), ["indexed_pages.elisa"], False), (("old_stores",), ["old_stores.elisa"], True)):
        workshop.noted.write_text("")
        subprocess.run([builder, "--compiler", workshop.compiler, "--python", sys.executable, *names],
                       env=environment, timeout=60, check=True)
        assert workshop.built() == built and all(("sqlite3" in call) == links for call in workshop.calls())


def test_python_asks_the_program_for_its_builds(workshop: Workshop, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    for name, value in workshop.environment.items():
        monkeypatch.setenv(name, value)
    monkeypatch.delenv(native.LEARN_SOURCES, raising=False)
    workshop.noted.write_text("")
    good, bad = tmp_path / "good.elisa", tmp_path / FAILING
    native.build(workshop.compiler, [good])
    assert good.with_suffix(SUFFIX).read_bytes() == b"replacement"
    good.with_suffix(SUFFIX).write_bytes(b"installed")
    with pytest.raises(subprocess.CalledProcessError):
        native.build(workshop.compiler, [good, bad])
    assert good.with_suffix(SUFFIX).read_bytes() == b"installed" and not bad.with_suffix(SUFFIX).exists()
    native.build_expert(workshop.compiler, good, workshop.runtime, tmp_path / "good.so")
    assert (tmp_path / "good.so").read_bytes() == b"library"
    with pytest.raises(ValueError, match="refused"):
        native.build_expert(workshop.compiler, good, workshop.runtime, tmp_path / "good.txt")


def test_without_the_program_python_says_how_to_make_it(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(native, "BUILDER", tmp_path / "elisa-agent-build")
    for call in (native.toolchain, native.tools, native.compile_flags, lambda: native.build(tmp_path, [tmp_path])):
        with pytest.raises(RuntimeError, match=r"make -C .*building"):
            call()
    with pytest.raises(SystemExit, match=r"make -C .*building"):
        native.main()


LEARN_INTERFACES = re.findall(r'^            "(\S+\.elisa)"', (Path(native.__file__).parent / "building/tools.elisa.inc").read_text(), re.MULTILINE)


def learn_sources(tmp_path: Path) -> Path:
    learn = tmp_path / "learn"
    for name in LEARN_INTERFACES:
        (learn / name).parent.mkdir(parents=True, exist_ok=True)
        (learn / name).touch()
    return learn


def test_tools_are_those_the_environment_names_or_the_installed_ones(
        workshop: Workshop, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    for name in (native.COMPILER, native.RUNTIME):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.setenv("PATH", str(tmp_path / "bin"))
    with pytest.raises(RuntimeError, match="no Elisa compiler"):
        native.tools()
    launcher = tmp_path / "bin/elisac-stage1"
    launcher.parent.mkdir()
    launcher.write_text("#!/bin/sh\n")
    launcher.chmod(0o755)
    with pytest.raises(RuntimeError, match="no run-time object beside"):
        native.tools()
    # The bundle, a compiler's own folder, and the folder of the launcher: the nearest goes first.
    for folder in ("lang/bundled/compiler/build/runtime", "build/runtime", "bin"):
        runtime = tmp_path / folder / "elisacore_runtime.o"
        runtime.parent.mkdir(parents=True, exist_ok=True)
        runtime.touch()
        assert native.tools() == (launcher, runtime)
    named = tmp_path / "other/scripts/compiler.sh"
    monkeypatch.setenv(native.COMPILER, str(named))
    assert native.toolchain() == {native.COMPILER: str(named)}
    beside = tmp_path / "other/build/runtime/elisacore_runtime.o"
    beside.parent.mkdir(parents=True)
    beside.touch()
    assert native.tools() == (named, beside)
    # A compiler that a caller chooses never gets the object of another one.
    assert native.toolchain(Path("/chosen/compiler")) == {native.COMPILER: "/chosen/compiler"}
    monkeypatch.setenv(native.RUNTIME, "/chosen.o")
    assert native.tools() == (named, Path("/chosen.o"))


@pytest.mark.parametrize("has_learn", [False, True])
def test_plugin_names_the_installed_compiler_and_counts_what_it_skipped(tmp_path: Path, has_learn: bool) -> None:
    (tmp_path / "bin").mkdir()
    launcher = tmp_path / "bin/elisac-stage1"
    launcher.write_text("#!/bin/sh\n")
    launcher.chmod(0o755)
    (tmp_path / "bin/elisacore_runtime.o").touch()
    (tmp_path / "conftest.py").write_text('pytest_plugins = ["nca.testing"]\n')
    (tmp_path / "test_native.py").write_text(
        "import os\nimport pytest\n"
        "@pytest.mark.parametrize('place', range(3))\n"
        "def test_native(place):\n"
        "    if 'ELISA_STAGE1' not in os.environ:\n"
        "        pytest.skip('requires the compiler')\n"
        "    assert os.environ['ELISA_STAGE1'].endswith('bin/elisac-stage1')\n"
        "    assert os.environ['ELISA_RUNTIME_OBJ'].endswith('bin/elisacore_runtime.o')\n")
    environment = {name: value for name, value in os.environ.items() if not name.startswith("ELISA_")}
    environment |= {"PATH": str(tmp_path / "bin"), "PYTHONPATH": str(Path(native.__file__).parents[2])}
    if has_learn:
        environment[native.LEARN_SOURCES] = str(tmp_path)
    run = subprocess.run([sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider", str(tmp_path)],
                         env=environment, cwd=tmp_path, capture_output=True, text=True, timeout=60, check=False)
    assert run.returncode == 0, run.stdout
    assert ("3 passed" in run.stdout) == has_learn
    if not has_learn:
        assert "3 requires the compiler" in run.stdout
        assert "no Elisa Learn sources: set ELISA_LEARN_SOURCES" in run.stdout


def test_flags_include_elisa_learn_where_a_folder_is_named(workshop: Workshop, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    learn = learn_sources(tmp_path)
    monkeypatch.setenv(native.LEARN_SOURCES, str(learn))
    assert native.compile_flags()[-2:] == ("-I", str(learn.resolve()))
    (learn / "estimation/temperature.elisa").unlink()
    with pytest.raises(ValueError, match="estimation/temperature"):
        native.compile_flags()
    with pytest.raises(ValueError, match="source folder"):
        native.compile_flags(tmp_path)
    monkeypatch.delenv(native.LEARN_SOURCES)
    assert native.compile_flags()[-2:] == ("-I", str(native.PUBLIC))


def _learning_without_kernels() -> Iterator[tuple[str, Callable[[], object]]]:
    """A call of each binding of the learning code that once had a Python form, with the kernel it needs."""
    session = object()
    yield "searches", lambda: doubling_rounds([], 1)
    yield "searches", lambda: first_of([])
    yield "gaze", lambda: Gaze((2, 2), 1, reach=1)
    yield "signs", lambda: Signed(lambda met: (), lambda met: ())
    yield "credit", lambda: Proposed(lambda place, met: (), lambda way: .5)
    yield "credit", lambda: least_met([], [], lambda one: (), 1)
    yield "learned", LibraryKernel
    yield "learned", lambda: Decisions(1, 0.5, 0.5)
    yield "learned", lambda: LearnedModel(b"")
    yield "learned", lambda: LearnedProgram(b"")
    yield "learned", lambda: LearnedModel.fit("a", "b", [], [])
    yield "teaching", Apprentice
    yield "teaching", lambda: merge_states([])
    yield "teaching", lambda: merge_choices([])
    yield "teaching", lambda: teach(lambda: session, lambda history: 0, clean=1, max_episodes=1)
    yield "teaching", lambda: practise(lambda: session, lambda history: 0, Machine({}, (0,)), (), clean=1, max_episodes=1)
    yield "relevance", lambda: Relevance(2, largest=1)


def test_learning_without_its_kernel_says_what_to_build() -> None:
    for kernel, call in _learning_without_kernels():
        with without_kernel(kernel), pytest.raises(RuntimeError, match=rf"python -m nca\.native nca\.native\.{kernel}"):
            call()


def test_required_backend_distinguishes_absence_from_optional_execution(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.delenv("NCA_NATIVE", raising=False)
    assert native.load("missing_hypothetical_kernel") is None
    # A folder of sources is no kernel.
    assert native.load("abi") is None
    monkeypatch.setenv("NCA_NATIVE", "required")
    with pytest.raises(ModuleNotFoundError, match="missing_hypothetical_kernel"):
        native.load("missing_hypothetical_kernel")
    with pytest.raises(ImportError, match="extension"):
        native.load("native", "nca")
    monkeypatch.setenv("NCA_NATIVE", "0")
    assert native.load("native", "nca") is None
    monkeypatch.setenv("NCA_NATIVE", "requierd")
    with pytest.raises(ValueError, match="NCA_NATIVE"):
        native.load("missing_hypothetical_kernel")


def test_broken_kernel_import_is_never_treated_as_absent(monkeypatch: pytest.MonkeyPatch) -> None:
    def broken(name: str) -> None:
        raise ModuleNotFoundError("missing dependency", name="dependency")

    monkeypatch.setenv("NCA_NATIVE", "1")
    monkeypatch.setattr(native.importlib, "import_module", broken)
    with pytest.raises(ModuleNotFoundError, match="missing dependency"):
        native.load("hypothetical_kernel")


SORTING_EXPERT = '''include "std:collections.elisa"

def less(left: u8, right: u8) -> bool:
    left < right

# The input's bytes in ascending order.
def step(input: view[u8], previous: view[u8], output: mutable view[u8], confidence: mutable f64&) -> i64 can[Memory.Allocate, Abort.Panic]:
    confidence <- 1.0
    return -1 if input.len > output.len
    ordered: mutable darray[u8] = [byte for byte in input]
    sort(ordered, less)
    for index, byte in ordered.enumerate() |output|:
        output[index] <- byte
    input.len.i64()

export fn nca_step_v1(input: view[u8], previous: view[u8], output: mutable view[u8], confidence: mutable f64&) -> i64 = step
'''


def test_an_expert_using_the_standard_collections_links_beside_the_runtime(tmp_path: Path) -> None:
    from nca.episodes import Expert, Session

    compiler, runtime = os.environ.get("ELISA_STAGE1"), os.environ.get("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to build an expert")
    source = tmp_path / "sorting.elisa"
    source.write_text(SORTING_EXPERT)
    native.build_expert(Path(compiler), source, Path(runtime), tmp_path / "sorting.so")
    session = Session([Expert(tmp_path / "sorting.so", "given", "answer")])
    result = session.run([b"\x03\x01\x02", b"\x09"], input_type="given", output_type="answer", capacity=8,
                         budget=2, confidence=1., feedback=[-1., -1.])
    assert [result.value(0), result.value(1)] == [b"\x01\x02\x03", b"\x09"]


def test_loading_follows_the_replaced_kernel_and_respects_mode(monkeypatch: pytest.MonkeyPatch) -> None:
    from types import ModuleType

    monkeypatch.setenv("NCA_NATIVE", "1")
    for _ in range(2):
        kernel = ModuleType("hypothetical.resident")
        monkeypatch.setitem(sys.modules, kernel.__name__, kernel)
        assert native.load("resident", "hypothetical") is kernel
    monkeypatch.setenv("NCA_NATIVE", "0")
    assert native.load("resident", "hypothetical") is None
    monkeypatch.setenv("NCA_NATIVE", "required")
    with pytest.raises(ImportError, match="not a compiled extension"):
        native.load("resident", "hypothetical")
