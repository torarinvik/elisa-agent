"""Builds keep the products whose inputs did not change, and never one that anything speaks against."""

import os
import signal
import subprocess
import sys
from collections.abc import Iterator
from contextlib import contextmanager
from pathlib import Path

import pytest
from build_workshop import EXPERT, KERNEL, SUFFIX, Workshop, built_workshop, learn_sources

from nca import native

KERNELS = ("first", "second", "third", "fourth", "fifth")
EVERYTHING = {*KERNELS, "answer"}


@pytest.fixture
def workshop(tmp_path: Path) -> Workshop:
    """A package of five kernels and an expert that share parts, built once."""
    workshop = built_workshop(tmp_path)
    workshop.install("version one")
    workshop.source("all.elisa.inc", "# for all\n")
    workshop.source("four.elisa.inc", 'include "./all.elisa.inc"\n')
    workshop.source("one.elisa.inc", 'include "./four.elisa.inc"\n')
    for name in KERNELS:
        part = {"first": "one", "fifth": "all"}.get(name, "four")
        workshop.source(f"{name}.elisa", f'include "./{part}.elisa.inc"\n' + KERNEL.format(name))
    workshop.source("experts/answer.elisa", 'include "../all.elisa.inc"\n' + EXPERT.format(1))
    assert rebuilt(workshop) == EVERYTHING
    return workshop


def rebuilt(workshop: Workshop, *words: str) -> set[str]:
    """The names of what a build compiles, which has to say how many those are."""
    done = workshop.run("--runtime", str(workshop.runtime), "--package", "hypothetical_parts", *words)
    assert done.returncode == 0, done.stderr
    names = [name.removesuffix(".elisa") for name in workshop.built()]
    assert done.stdout == f"built {len(names)}, kept {len(EVERYTHING) - len(names)}\n"
    return set(names)


@contextmanager
def held_build(workshop: Workshop, pipe: Path) -> Iterator[subprocess.Popen[str]]:
    """A build whose compiler has begun and waits for a line in the pipe."""
    os.mkfifo(pipe)
    # What one compiler alone says is told at once.
    with workshop.start("--jobs", "1", HELD=str(pipe)) as build:
        try:
            assert build.stdout is not None and build.stdout.readline() == "started\n"
            yield build
        finally:
            build.kill()


def test_an_edit_builds_what_includes_it(workshop: Workshop) -> None:
    before = workshop.files()
    assert rebuilt(workshop) == set() and workshop.files() == before
    for part, reached in (("one", {"first"}), ("four", {"first", "second", "third", "fourth"}), ("all", EVERYTHING)):
        path = workshop.package / f"{part}.elisa.inc"
        text = path.read_text()
        path.write_text(text + "# edited\n")
        assert rebuilt(workshop) == reached
        # A file that was only touched is the same file.
        path.touch()
        assert rebuilt(workshop) == set()
        path.write_text(text)
        assert rebuilt(workshop) == reached
    # A part that a source includes from now on counts too.
    workshop.source("late.elisa.inc", "# late\n")
    workshop.source("second.elisa", 'include "./late.elisa.inc"\n' + KERNEL.format("second"))
    assert rebuilt(workshop) == {"second"}
    workshop.source("late.elisa.inc", "# later\n")
    assert rebuilt(workshop) == {"second"}


def test_another_environment_and_another_compiler_build_everything(workshop: Workshop) -> None:
    workshop.environment["ELISACORE_FAST_MATH"] = "1"
    assert rebuilt(workshop) == EVERYTHING and rebuilt(workshop) == set()
    del workshop.environment["ELISACORE_FAST_MATH"]
    assert rebuilt(workshop) == EVERYTHING
    workshop.environment["HYPOTHETICAL_SETTING"] = "1"
    assert rebuilt(workshop) == set()
    for change in (lambda: workshop.install("version two"), lambda: workshop.runtime.write_text("another"),
                   lambda: workshop.compiler.write_text(workshop.compiler.read_text() + "# another\n")):
        change()
        assert rebuilt(workshop) == EVERYTHING and rebuilt(workshop) == set()
    # A compiler whose own program is not found could be any version.
    workshop.product.unlink()
    assert rebuilt(workshop) == EVERYTHING and rebuilt(workshop) == EVERYTHING


def test_other_flags_build_everything(workshop: Workshop, tmp_path: Path) -> None:
    learn = learn_sources(tmp_path)
    assert rebuilt(workshop, "--learn", str(learn)) == EVERYTHING
    assert rebuilt(workshop, "--learn", str(learn)) == set()
    assert rebuilt(workshop) == EVERYTHING


def test_the_compiler_keeps_its_objects_beside_the_products(workshop: Workshop, tmp_path: Path) -> None:
    folders = Path(f"{workshop.noted}.objects")
    beside = {str(workshop.package / place / "__pycache__/objects") for place in ("", "experts")}
    for wanted in (beside, {str(tmp_path / "elsewhere")}):
        folders.write_text("")
        assert workshop.run("--runtime", str(workshop.runtime), "--package", workshop.package.name, "--rebuild").returncode == 0
        assert set(folders.read_text().split()) == wanted
        workshop.environment["ELISA_STAGE1_OBJECT_CACHE_DIR"] = str(tmp_path / "elsewhere")


def test_a_product_is_kept_only_as_it_was_built(workshop: Workshop) -> None:
    library, expert = workshop.package / f"first{SUFFIX}", workshop.package / "experts/answer.so"
    mark = workshop.package / "__pycache__" / f"{library.name}.built"
    assert mark.stat().st_size == 32
    for spoil, name in ((library.unlink, "first"), (expert.unlink, "answer"), ((workshop.package / "first.pyi").unlink, "first"),
                        (lambda: library.write_bytes(b"another build"), "first"), (lambda: expert.write_bytes(b""), "answer"),
                        (mark.unlink, "first"), (lambda: mark.write_bytes(mark.read_bytes()[:-1]), "first"),
                        (lambda: mark.write_bytes(mark.with_name(f"fifth{SUFFIX}.built").read_bytes()), "first")):
        spoil()
        assert rebuilt(workshop) == {name} and rebuilt(workshop) == set()
    mark.unlink()
    mark.mkdir()
    # A mark that can be neither read nor written costs a build each time, and nothing else.
    assert rebuilt(workshop) == {"first"} and rebuilt(workshop) == {"first"}


def test_everything_is_built_on_request(workshop: Workshop) -> None:
    assert rebuilt(workshop, "--rebuild") == EVERYTHING
    assert rebuilt(workshop) == set()
    package = ("--package", "hypothetical_parts", "--runtime", str(workshop.runtime))
    assert workshop.run(*package, "third", "--rebuild").stdout == "built 1, kept 0\n"
    assert workshop.run(*package, "third", "fifth").stdout == "built 0, kept 2\n"


@pytest.mark.parametrize("request_to_stop", [signal.SIGTERM, signal.SIGKILL])
def test_an_interrupted_build_marks_nothing(workshop: Workshop, tmp_path: Path, request_to_stop: signal.Signals) -> None:
    before = workshop.files()
    edited = workshop.source("all.elisa.inc", "# edited\n")
    pipe = tmp_path / "pipe"
    with held_build(workshop, pipe) as build:
        build.send_signal(request_to_stop)
        if request_to_stop == signal.SIGKILL:
            # The compiler outlives a program that could not stop it, and ends once it gets its line.
            pipe.write_text("\n")
        assert build.wait(timeout=20) != 0
    left = workshop.files()
    assert all(left[name] == content for name, content in before.items() if name != edited.name)
    assert rebuilt(workshop) == EVERYTHING and rebuilt(workshop) == set()


def test_an_edit_during_a_build_is_built_the_next_time(workshop: Workshop, tmp_path: Path) -> None:
    part = workshop.source("one.elisa.inc", "# edited\n")
    with held_build(workshop, tmp_path / "pipe") as build:
        part.write_text("# edited meanwhile\n")
        (tmp_path / "pipe").write_text("\n")
        assert build.communicate(timeout=20)[0] == "built 1, kept 5\n"
    assert rebuilt(workshop) == {"first"} and rebuilt(workshop) == set()


def test_of_two_builds_at_once_the_last_product_counts(workshop: Workshop, tmp_path: Path) -> None:
    part = workshop.source("one.elisa.inc", "# edited\n")
    library = workshop.package / f"first{SUFFIX}"
    with held_build(workshop, tmp_path / "pipe") as build:
        # Another build of a later text ends first and leaves its mark. Then the earlier one puts its product in place.
        part.write_text("# edited meanwhile\n")
        assert rebuilt(workshop) == {"first"} and library.read_bytes() == b"replacement"
        (tmp_path / "pipe").write_text("\n")
        assert build.wait(timeout=20) == 0
    assert library.read_bytes() == b"held"
    assert rebuilt(workshop) == {"first"} and library.read_bytes() == b"replacement" and rebuilt(workshop) == set()
    # Two of the same text leave one product with the mark of either.
    part.write_text("# once more\n")
    with workshop.start() as one, workshop.start() as other:
        assert one.wait(timeout=20) == 0 and other.wait(timeout=20) == 0
    assert rebuilt(workshop) <= {"first"} and rebuilt(workshop) == set()


def test_the_compiler_names_the_files_of_a_kernel(tmp_path: Path) -> None:
    compiler = os.environ.get(native.COMPILER)
    if not compiler or not native.BUILDER.is_file():
        pytest.skip("set ELISA_STAGE1 and make the program that builds native code")
    (tmp_path / "parts").mkdir()
    part, source = tmp_path / "parts/answer.elisa.inc", tmp_path / "answering.elisa"
    part.write_text("def answer() -> i64:\n    41\n")
    source.write_text('include "./parts/answer.elisa.inc"\n\nexport pymodule answering:\n    fn answer\n')

    def told() -> str:
        words = ("--compiler", compiler, "--python", sys.executable, "--source", str(source))
        done = subprocess.run([native.BUILDER, *words], capture_output=True, text=True, timeout=60, check=False)
        assert done.returncode == 0, done.stderr
        return done.stdout.splitlines()[-1]

    def answer() -> str:
        return subprocess.run([sys.executable, "-c", "import answering; print(answering.answer())"], cwd=tmp_path,
                              env={"PYTHONPATH": str(tmp_path)}, capture_output=True, text=True, check=True).stdout

    assert (told(), told(), answer()) == ("built 1, kept 0", "built 0, kept 1", "41\n")
    part.write_text(part.read_text().replace("41", "42"))
    assert (told(), told(), answer()) == ("built 1, kept 0", "built 0, kept 1", "42\n")
