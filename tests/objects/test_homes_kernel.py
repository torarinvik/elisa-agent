"""The kernel's homes of named agents: locks against the same rules in Python, blobs, names and hosts."""

from __future__ import annotations

import hashlib
import os
import signal
import sys
import tomllib
from pathlib import Path
from random import Random
from threading import Thread
from time import monotonic, sleep

import homes_reference as reference
import pytest

from nca import agents, native
from nca.agents import Lock, Package


def drawn(random: Random) -> Lock:
    texts = ("a", "nca-example", "é😀", 'quoted "\\', "1.0.0")
    names = random.sample(["reader", "counter", "é", "z-9"], random.randint(0, 4))
    return Lock(random.choice(("1.0", "2.1")), tuple(
        Package(name, random.choice((None, *texts)), random.choice((None, "1", "2")), "sha256:" + random.choice("ab") * 64)
        for name in names))


@pytest.mark.parametrize("seed", range(200))
def test_locks_match_the_reference(seed: int, tmp_path: Path) -> None:
    random = Random(seed)
    lock, other = drawn(random), drawn(random)
    assert lock.text() == reference.text(lock)
    path = tmp_path / "agent.lock"
    path.write_text(lock.text())
    assert Lock.read(path) == lock
    # An environment may hold one name twice, and then the later counts.
    held = other.packages + drawn(random).packages
    assert agents.differences(lock, held, other.core) == reference.differences(lock, held, other.core)
    assert agents.differences(lock, lock.packages, lock.core) == []


@pytest.mark.parametrize("text", ["", "{", "[]", '{"elisa-agent-lock": 2, "core": {"version": "1"}, "packages": []}',
                                  '{"elisa-agent-lock": 1, "packages": []}',
                                  '{"elisa-agent-lock": 1, "core": {"version": 1}, "packages": []}'])
def test_damaged_locks_are_refused(text: str, tmp_path: Path) -> None:
    path = tmp_path / "agent.lock"
    with pytest.raises(OSError):
        Lock.read(path)
    path.write_text(text)
    with pytest.raises(ValueError, match="not an elisa-agent lock"):
        Lock.read(path)


def test_blobs_of_every_size_are_kept_whole_and_sealed(tmp_path: Path) -> None:
    source, home = tmp_path / "source", tmp_path / "new" / "home"
    for size in (0, 1, 65535, 65536, 65537, 300_000):
        source.write_bytes(os.urandom(size))
        digest = agents.admit_blob(source, home)
        kept = home / "blobs" / "sha256" / digest.removeprefix("sha256:")
        assert kept.read_bytes() == source.read_bytes()
        assert kept.name == hashlib.sha256(source.read_bytes()).hexdigest()
        assert kept.stat().st_mode & 0o777 == 0o400
    assert len(list(kept.parent.iterdir())) == 6 and kept.parent.stat().st_mode & 0o777 == 0o700
    for missing in (tmp_path / "missing", tmp_path):
        with pytest.raises(OSError):
            agents.admit_blob(missing, home)
    assert len(list(kept.parent.iterdir())) == 6


def test_names_of_agents() -> None:
    kernel = native.required("homes")
    for name in ("a", "0", "a.b_c-9", "x" * 64):
        assert kernel.valid_name(name.encode())
    for name in ("", ".a", "-a", "A", "a/b", "a\0", "é", "x" * 65):
        assert not kernel.valid_name(name.encode())


def test_what_a_host_starts_keeps_the_instance(tmp_path: Path) -> None:
    kernel, home = native.required("homes"), os.fsencode(tmp_path)
    kernel.create_agent(home, b"", b"worker")
    ready = tmp_path / "ready"
    child = f"import pathlib, time; pathlib.Path({str(ready)!r}).touch(); time.sleep(1)"
    host = f"import subprocess, sys; subprocess.Popen([sys.executable, '-c', {child!r}], close_fds=False)"
    quick = b"".join(part.encode() + b"\0" for part in (sys.executable, "-c", ""))
    lasting = b"".join(part.encode() + b"\0" for part in (sys.executable, "-c", host))
    assert kernel.host_agent(home, b"", b"worker", 0, lasting)["status"] == 0
    with pytest.raises(kernel.HomeError):
        kernel.host_agent(home, b"", b"worker", 1, quick)
    while not ready.exists():
        pass
    limit = monotonic() + 30
    while monotonic() < limit:
        try:
            assert kernel.host_agent(home, b"", b"worker", 1, quick)["status"] == 0
            return
        except kernel.HomeError:
            sleep(.05)
    pytest.fail("the instance stayed taken")


def test_a_host_answers_its_status_or_signal_while_other_threads_run(tmp_path: Path) -> None:
    kernel, home = native.required("homes"), os.fsencode(tmp_path)

    def run(*command: str, number: int = 0) -> int:
        words = b"".join(part.encode() + b"\0" for part in command)
        return kernel.host_agent(home, b"", b"worker", number, words)["status"]

    with pytest.raises(kernel.HomeError):
        run(sys.executable, "-c", "")
    kernel.create_agent(home, b"", b"worker")
    with pytest.raises(kernel.HomeError):
        kernel.create_agent(home, b"", b"worker")
    assert run(sys.executable, "-c", "raise SystemExit(7)") == 7
    assert run(sys.executable, "-c", f"import os; os.kill(os.getpid(), {signal.SIGKILL.value})", number=1) == -signal.SIGKILL
    seen: list[int] = []
    # The program says that it runs. The lock's file would not: the run before has left it there.
    running = tmp_path / "running"
    program = f"import pathlib, time; pathlib.Path({str(running)!r}).touch(); time.sleep(.5)"
    waiting = Thread(target=lambda: seen.append(run(sys.executable, "-c", program, number=1)))
    waiting.start()
    while waiting.is_alive() and not running.exists():
        sleep(0.001)
    with pytest.raises(kernel.HomeError):
        while waiting.is_alive():
            run(sys.executable, "-c", "", number=1)
    waiting.join()
    assert seen == [0]
    for command in (("/no/such/program",), ()):
        with pytest.raises(kernel.HomeError):
            run(*command)


def test_the_native_core_version_is_the_projects() -> None:
    root = Path(__file__).parents[2]
    stated = tomllib.loads((root / "pyproject.toml").read_text())["project"]["version"]
    assert f'CoreVersion: sview = "{stated}"' in (root / "src/nca/native/homes/core_version.elisa.inc").read_text()
