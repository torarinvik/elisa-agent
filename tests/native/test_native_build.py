"""The native builder locates optional packages without a fixed catalog."""

import os
import subprocess
import sys
import sysconfig
from collections.abc import Callable, Iterator
from contextlib import ExitStack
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


def test_builder_finds_kernels_in_an_independently_installed_package(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    package = tmp_path / "hypothetical_kernels"
    package.mkdir()
    (package / "__init__.py").write_text('"""Hypothetical plugin."""\n')
    first, second = package / "first.elisa", package / "second.elisa"
    first.write_text("# kernel fixture\nexport pymodule first:\n    fn run\n")
    second.write_text("# kernel fixture\nexport pymodule second:\n    fn run\n")
    monkeypatch.syspath_prepend(str(tmp_path))
    monkeypatch.setattr(sys, "argv", ["native", "--compiler", "/compiler", "--package",
                                      "hypothetical_kernels", "first"])
    calls = []

    def build(compiler: Path, sources: list[Path], learn: Path | None = None) -> None:
        calls.append((compiler, sources))

    monkeypatch.setattr(native, "build", build)
    native.main()
    assert calls == [(Path("/compiler"), [first])]
    monkeypatch.setattr(sys, "argv", [*sys.argv, "missing"])
    with pytest.raises(SystemExit):
        native.main()
    assert len(calls) == 1


def test_builder_builds_kernels_and_experts_and_skips_included_parts(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    package = tmp_path / "hypothetical_parts"
    (package / "experts").mkdir(parents=True)
    (package / "__init__.py").write_text('"""Hypothetical plugin."""\n')
    kernel, part = package / "kernel.elisa", package / "part.elisa"
    expert, second = package / "experts" / "answer.elisa", package / "experts" / "join.elisa"
    learner = package / "experts" / "table.elisa"
    kernel.write_text('include "./part.elisa"\n\nexport pymodule kernel:\n    fn run\n')
    part.write_text("# only included\ndef run() -> i64:\n    0\n")
    expert.write_text("export fn nca_step_v1(input: view[u8], previous: view[u8], output: mutable view[u8], "
                      "confidence: mutable f64&) -> i64 = answer\n")
    second.write_text("export fn nca_step_v2(storage: view[u8], starts: view[i64], stops: view[i64], "
                      "previous: view[u8], output: mutable view[u8], confidence: mutable f64&) -> i64 = join\n")
    learner.write_text("export fn nca_fit_v1(inputs: view[u8], input_ends: view[i64], answers: view[u8], "
                       "answer_ends: view[i64], parameters: mutable view[u8]) -> i64 = fit\n")
    assert [native.role(path) for path in (kernel, part, expert, second, learner)] == [
        "kernel", None, "expert", "expert", "expert"]
    monkeypatch.syspath_prepend(str(tmp_path))
    kernels: list[list[Path]] = []
    experts: list[tuple[Path, Path, Path, Path | None]] = []
    monkeypatch.setattr(native, "build", lambda compiler, sources, learn=None: kernels.append(sources))

    def stage(staging: ExitStack, compiler: Path, source: Path, runtime: Path,
              output: Path, learn: Path | None) -> Path:
        experts.append((source, runtime, output, learn))
        library = tmp_path / output.name
        library.touch()
        return library

    monkeypatch.setattr(native, "_stage_expert", stage)
    monkeypatch.setattr(sys, "argv", ["native", "--compiler", "/compiler", "--runtime", "/runtime.o",
                                      "--package", "hypothetical_parts", "--learn", "/learn"])
    native.main()
    assert kernels == [[kernel]]
    assert experts == [(expert, Path("/runtime.o"), expert.with_suffix(".so"), Path("/learn")),
                       (second, Path("/runtime.o"), second.with_suffix(".so"), Path("/learn")),
                       (learner, Path("/runtime.o"), learner.with_suffix(".so"), Path("/learn"))]
    monkeypatch.delenv("ELISA_RUNTIME_OBJ", raising=False)
    monkeypatch.setattr(sys, "argv", ["native", "--compiler", "/compiler", "--package", "hypothetical_parts",
                                      "answer"])
    with pytest.raises(SystemExit):
        native.main()
    assert len(experts) == 3


@pytest.mark.parametrize("failure", ["second.so", "kernel.elisa"])
def test_mixed_package_preserves_all_outputs_on_build_failure(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch, failure: str) -> None:
    package = tmp_path / "mixed_parts"
    package.mkdir()
    (package / "__init__.py").touch()
    (package / "kernel.elisa").write_text("export pymodule kernel:\n")
    for name in ("first", "second"):
        (package / f"{name}.elisa").write_text("export fn nca_step_v1(\n")
        (package / f"{name}.so").write_bytes(b"installed")
    (package / ("kernel" + sysconfig.get_config_var("EXT_SUFFIX"))).write_bytes(b"installed")
    (package / "kernel.pyi").write_bytes(b"installed")
    before = {path: path.read_bytes() for path in package.iterdir()}

    def run(command: list[str], *, check: bool, env: dict[str, str] | None = None) -> None:
        target = Path(command[command.index("-o") + 1])
        target.write_bytes(b"replacement")
        if env is not None:
            (target.parent / "kernel.pyi").write_bytes(b"replacement")
        if target.name == failure or Path(command[-1]).name == failure:
            raise RuntimeError("build failed")

    monkeypatch.syspath_prepend(str(tmp_path))
    monkeypatch.setattr(native.subprocess, "run", run)
    monkeypatch.setattr(sys, "argv", ["native", "--compiler", "compiler", "--runtime", "runtime.o",
                                      "--package", package.name])
    with pytest.raises(RuntimeError, match="build failed"):
        native.main()
    assert {path: path.read_bytes() for path in package.iterdir()} == before


def test_builder_rejects_a_missing_package(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(sys, "argv", ["native", "--compiler", "/compiler", "--package",
                                      "hypothetical_missing_package"])
    with pytest.raises(SystemExit):
        native.main()


def test_build_requires_strict_floating_point_for_reference_equivalence(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    calls = []

    def run(command: list[str], *, check: bool, env: dict[str, str]) -> None:
        Path(command[-2]).touch()
        calls.append((command, check, env))

    monkeypatch.setattr(native.subprocess, "run", run)
    compiler, source = tmp_path / "compiler", tmp_path / "kernel.elisa"
    native.build(compiler, [source])
    assert len(calls) == 1
    command, check, environment = calls[0]
    assert command[0] == str(compiler) and command[-1] == str(source)
    assert "-fstrict-fp" in command
    assert "-Wnever-leak=strict" in command
    assert check and environment["PYTHON_BIN"] == sys.executable


def test_failed_kernel_batch_preserves_installed_extensions(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    sources = [tmp_path / "first.elisa", tmp_path / "second.elisa"]
    outputs = [source.with_suffix(sysconfig.get_config_var("EXT_SUFFIX")) for source in sources]
    stubs = [source.with_suffix(".pyi") for source in sources]
    for output in outputs + stubs:
        output.write_bytes(b"installed")

    def run(command: list[str], *, check: bool, env: dict[str, str]) -> None:
        candidate = Path(command[-2])
        candidate.write_bytes(b"replacement")
        (candidate.parent / Path(command[-1]).with_suffix(".pyi").name).write_bytes(b"stub")
        if command[-1] == str(sources[1]):
            raise RuntimeError("link failed")

    monkeypatch.setattr(native.subprocess, "run", run)
    with pytest.raises(RuntimeError, match="link failed"):
        native.build(Path("compiler"), sources)
    assert set(tmp_path.iterdir()) == set(outputs + stubs)
    assert all(output.read_bytes() == b"installed" for output in outputs + stubs)
    native.build(Path("compiler"), sources[:1])
    assert outputs[0].read_bytes() == b"replacement"
    assert outputs[1].read_bytes() == b"installed"
    assert [stub.read_bytes() for stub in stubs] == [b"stub", b"installed"]
    assert set(tmp_path.iterdir()) == set(outputs + stubs)


def learn_sources(tmp_path: Path) -> Path:
    learn = tmp_path / "learn"
    for name in native.LEARN_INTERFACES:
        (learn / name).parent.mkdir(parents=True, exist_ok=True)
        (learn / name).touch()
    return learn


def test_tools_are_those_the_environment_names_or_the_installed_ones(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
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


def test_standalone_expert_uses_explicit_learn_before_environment(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    learn = learn_sources(tmp_path)
    monkeypatch.setenv(native.LEARN_SOURCES, str(tmp_path / "obsolete"))
    output = tmp_path / "expert.so"
    monkeypatch.setattr(sys, "argv", ["native", "--compiler", "compiler", "--runtime", "runtime.o",
                                      "--expert", "expert.elisa", "--output", str(output), "--learn", str(learn)])

    def run(command: list[str], *, check: bool, env: dict[str, str] | None = None) -> None:
        assert check
        if command[0] == "cc":
            Path(command[-1]).touch()
        else:
            includes = [command[i + 1] for i, flag in enumerate(command) if flag == "-I"]
            assert includes == [str(native.ABI), str(native.PUBLIC), str(learn.resolve())]
            # Without this, Linux on x86-64 refuses to link the object into a shared library.
            assert env is not None and env["ELISA_STAGE1_PIC"] == "1"

    monkeypatch.setattr(native.subprocess, "run", run)
    native.main()
    assert output.is_file()


def test_build_searches_elisa_learn_sources_for_shared_algorithms(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    learn = learn_sources(tmp_path)
    calls = []

    def run(command: list[str], *, check: bool, env: dict[str, str]) -> None:
        Path(command[-2]).touch()
        calls.append(command)

    monkeypatch.setattr(native.subprocess, "run", run)
    monkeypatch.delenv(native.LEARN_SOURCES, raising=False)
    native.build(tmp_path / "compiler", [tmp_path / "kernel.elisa"], learn)
    flags = calls[0]
    assert [flags[i + 1] for i, flag in enumerate(flags) if flag == "-I"] == [str(native.ABI), str(native.PUBLIC), str(learn.resolve())]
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


def test_failed_link_preserves_installed_expert(tmp_path: Path,
                                                monkeypatch: pytest.MonkeyPatch) -> None:
    target = tmp_path / "example.so"
    target.write_bytes(b"existing")

    def run(command: list[str], *, check: bool, env: dict[str, str] | None = None) -> None:
        assert check
        if command[0] == "cc":
            Path(command[-1]).write_bytes(b"partial")
            raise RuntimeError("link failure")
        assert "-Wnever-leak=strict" in command and "-fstrict-fp" in command
        assert "obj" in command and "-O2" in command

    monkeypatch.setattr(native.subprocess, "run", run)
    with pytest.raises(RuntimeError, match="link failure"):
        native.build_expert(Path("compiler"), Path("expert.elisa"), Path("runtime.o"), target)
    assert target.read_bytes() == b"existing"
    assert list(tmp_path.iterdir()) == [target]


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


def test_the_import_of_old_stores_requires_explicit_selection(monkeypatch: pytest.MonkeyPatch) -> None:
    builds: list[list[Path]] = []
    monkeypatch.setattr(native, "build", lambda compiler, sources, learn=None: builds.append(sources))
    command = ["native", "--compiler", "/compiler"]
    monkeypatch.setattr(sys, "argv", command)
    native.main()
    assert any(source.stem == "indexed_pages" for source in builds[0])
    assert all("sqlite3" not in native.link_flags(source) for source in builds[0])
    monkeypatch.setattr(sys, "argv", [*command, "old_stores"])
    native.main()
    old, = builds[1]
    assert old.stem == "old_stores"
    assert native.link_flags(old) == ("-l", "sqlite3")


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
