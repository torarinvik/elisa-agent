"""Several products made at once: which first, what they say, and what is left where one fails or the build is stopped."""

import signal
import time
from collections.abc import Callable
from pathlib import Path

import pytest
from build_workshop import FAILING, KERNEL, SUFFIX, Workshop, built_workshop

PACKAGE = ("--package", "hypothetical_parts")


@pytest.fixture
def workshop(tmp_path: Path) -> Workshop:
    """The compiler can be told, and there are three kernels of different sizes."""
    workshop = built_workshop(tmp_path)
    workshop.install("one")
    for name, lines in (("first", 1), ("second", 3), ("third", 2)):
        workshop.source(f"{name}.elisa", "# longer\n" * lines + KERNEL.format(name))
    return workshop


def awaited(holds: Callable[[], bool]) -> None:
    end = time.monotonic() + 20
    while not holds():
        assert time.monotonic() < end
        time.sleep(.01)


def test_as_many_run_at_once_as_are_asked_for(workshop: Workshop) -> None:
    # Each compiler waits until three of them run, and fails where that never comes.
    workshop.environment["MEETING"] = "3"
    done = workshop.run(*PACKAGE, "--jobs", "3")
    assert done.returncode == 0, done.stderr
    assert workshop.running() == [] and all((workshop.package / f"{name}{SUFFIX}").is_file() for name in ("first", "second", "third"))
    # What each says stands together, whichever ends first.
    told = done.stdout.splitlines()
    assert told[-1] == "built 3, kept 0"
    assert sorted(zip(told[:-1:2], told[1:-1:2], strict=True)) == [
        (f"{name}.elisa begins", f"{name}.elisa ends") for name in ("first", "second", "third")]
    Path(f"{workshop.noted}.running").unlink()
    workshop.environment["MEETING"] = "2"
    refused = workshop.run(*PACKAGE, "--rebuild", "--jobs", "1")
    assert refused.returncode == 1 and "ended with status 5" in refused.stderr


def test_the_products_of_the_largest_sources_are_begun_first(workshop: Workshop) -> None:
    assert workshop.run(*PACKAGE, "--jobs", "1").returncode == 0
    assert workshop.built() == ["second.elisa", "third.elisa", "first.elisa"]
    # Without the compiler's own program nothing tells the sizes, and the order is that of the names.
    workshop.product.unlink()
    assert workshop.run(*PACKAGE, "--jobs", "1").returncode == 0
    assert workshop.built() == ["first.elisa", "second.elisa", "third.elisa"]


def test_a_failure_ends_those_that_run_beside_it_and_leaves_nothing(workshop: Workshop) -> None:
    assert workshop.run(*PACKAGE).returncode == 0
    for name in ("first", "second"):
        source = workshop.package / f"{name}.elisa"
        source.write_text(source.read_text() + "# edited\n")
    workshop.source(FAILING, KERNEL.format("fails"))
    workshop.source("slow.elisa", KERNEL.format("slow"))
    before = workshop.files()
    workshop.environment["MEETING"] = "4"
    failed = workshop.run(*PACKAGE, "--jobs", "4")
    assert failed.returncode == 1 and f"ended with status 3 in building {workshop.package / FAILING}" in failed.stderr
    assert workshop.running() == [] and workshop.files() == before
    assert not any(path.is_dir() for path in workshop.package.glob("*.elisa.*"))
    # Nothing counts as built, also of what had ended before.
    del workshop.environment["MEETING"]
    (workshop.package / FAILING).unlink()
    (workshop.package / "slow.elisa").unlink()
    done = workshop.run(*PACKAGE)
    assert done.stdout == "built 2, kept 1\n" and set(workshop.built()) == {"first.elisa", "second.elisa"}


@pytest.mark.parametrize("request_to_stop", [signal.SIGINT, signal.SIGTERM])
def test_a_request_to_stop_ends_all_that_run(workshop: Workshop, request_to_stop: signal.Signals) -> None:
    for name in ("first", "second", "third"):
        (workshop.package / f"{name}.elisa").unlink()
    for folder in ("one", "two"):
        (workshop.package / folder).mkdir()
        workshop.source(f"{folder}/slow.elisa", KERNEL.format("slow"))
    before = workshop.files()
    with workshop.start(MEETING="2") as build:
        awaited(lambda: Path(f"{workshop.noted}.running").is_file() and len(workshop.running()) == 2)
        build.send_signal(request_to_stop)
        _, told = build.communicate(timeout=20)
    assert build.returncode == 128 + request_to_stop and "error: stopped in building" in told
    assert workshop.running() == [] and workshop.files() == before
    assert not any(path.is_dir() for path in workshop.package.glob("*/*.elisa.*"))
