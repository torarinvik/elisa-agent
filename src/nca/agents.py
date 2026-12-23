"""Named agents kept in a per-user home, and the ``elisa-agent`` command.

An agent is a lock: the core version and, for each expert package it was
created with, the distribution that contributed it, that distribution's
version and the reference of the object it put into the store. Objects are
content-addressed, so every agent shares one store and equal experts are kept
once. The home is ``$ELISA_AGENT_HOME``, else ``$ELISAPKG_HOME/agent``, else
``~/.elisapkg/agent``::

    store/                   every agent's objects, one file per digest
    blobs/sha256/DIGEST      large files such as weights, one per digest
    agents/NAME/agent.lock   what the agent consists of
    agents/NAME/instances/   one directory of state per spawned instance

Weights too large to ship inside a distribution are blobs: raw files kept
beside the store under their SHA-256. An expert names the digest in its
stored object, so the object's reference changes whenever the weights do, and
asks ``blob`` for the file when it loads.

A lock is checked against the running environment before an agent is
installed from it or spawned: each package must be contributed at the locked
version and give the locked reference. ``nca.catalog`` installs packages
from the index; a lock itself fetches nothing.
"""

from __future__ import annotations

import os
import sys
from array import array
from collections.abc import Iterator, Sequence
from contextlib import contextmanager, nullcontext
from dataclasses import dataclass
from importlib import metadata
from itertools import accumulate
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Any

from nca import native
from nca.kernel import Kernel
from nca.objects import Composite, Store
from nca.packages import GROUP, discover, install as install_modules

CORE = "nca"


@dataclass(frozen=True)
class Package:
    """One expert package as an agent holds it."""

    name: str
    distribution: str | None
    version: str | None
    ref: str


def _packed(packages: Sequence[Package]) -> tuple[bytes, array[int]]:
    """The texts of the packages and where each ends, as the kernel takes them. A text that is not known is empty."""
    texts = [text or "" for package in packages
             for text in (package.name, package.distribution, package.version, package.ref)]
    joined = "".join(texts)
    packed = joined.encode()
    return packed, array("q", accumulate(map(len, texts if len(packed) == len(joined) else map(str.encode, texts))))


def _asked(function: str, about: object, *arguments: object) -> Any:
    kernel = native.required("homes")
    try:
        return getattr(kernel, function)(*arguments)
    except kernel.HomeError as error:
        kind, reason = {
            "Name": (ValueError, "is not an agent name: use 1 to 64 lowercase letters, digits, '.', '_' or '-', "
                                 "starting with a letter or digit"),
            "Taken": (ValueError, "already exists"), "NoAgent": (ValueError, "does not exist"),
            "NoInstance": (ValueError, "has no such instance"), "Running": (ValueError, "already has a running host"),
            "Program": (FileNotFoundError, "names a host program that cannot be started"),
            "File": (OSError, "cannot be read or written"), "Changed": (OSError, "changed while it was admitted"),
            "Lock": (ValueError, "is not an elisa-agent lock of version 1"),
            "Packages": (ValueError, "is not a sound folder of packages")}[error.variant]
        raise kind(f"{about} {reason}") from error


@dataclass(frozen=True)
class Lock:
    core: str
    packages: tuple[Package, ...]

    def text(self) -> str:
        """The lock as a file holds it."""
        return _asked("lock_text", "the lock", CORE.encode(), self.core.encode(), *_packed(self.packages)).decode()

    @classmethod
    def read(cls, path: Path) -> Lock:
        found = _asked("read_lock", path, os.fsencode(path))
        ends = [0, *found["ends"]]
        texts = [found["texts"][start:end].decode() or None for start, end in zip(ends, ends[1:])]
        return cls(found["core"].decode(), tuple(map(Package, *(texts[column::4] for column in range(4)))))


def home() -> Path:
    """The agent home of the current user."""
    if path := native.required("homes").home_path():
        return Path(os.fsdecode(path))
    raise RuntimeError("state the agent home in ELISA_AGENT_HOME, for this user has none")


def _blob_path(sha256: str) -> Path:
    digest = sha256.removeprefix("sha256:")
    try:
        path = native.required("homes").blob_path(os.fsencode(home()), digest.encode())
    except native.required("homes").HomeError as error:
        raise ValueError(f"{sha256!r} is not a SHA-256 digest of 64 lowercase hexadecimal digits") from error
    return Path(os.fsdecode(path[:-1]))


def blob(sha256: str) -> Path:
    """The local file of the admitted blob with digest ``sha256``.

    The digest was verified when the blob was admitted and is not recomputed
    here, so loading a large file does not read it twice.
    """
    path = _blob_path(sha256)
    if not path.is_file():
        raise LookupError(f"blob sha256:{path.name} is not in {path.parent}; "
                          "admit the file with nca.agents.admit_blob")
    return path


def admit_blob(source: Path, root: Path | None = None) -> str:
    """Copy the file ``source`` into the blob directory of ``root``, by default
    the agent home, and return its digest as ``sha256:…``. Admitting equal
    contents again changes nothing."""
    digest = _asked("admit_blob", source, os.fsencode(home() if root is None else root), os.fsencode(source))
    return f"sha256:{digest.decode()}"


def core_version() -> str:
    return metadata.version(CORE)


def installed(store: Store) -> tuple[Package, ...]:
    """Every expert package this environment contributes, put into ``store``."""
    references = dict(discover(store).items())
    found = []
    for entry in sorted(metadata.entry_points(group=GROUP), key=lambda entry: entry.name):
        distribution = entry.dist
        found.append(Package(entry.name, None if distribution is None else distribution.name,
                             None if distribution is None else distribution.version,
                             references[entry.name]))
    return tuple(found)


def differences(lock: Lock, current: Sequence[Package], core: str) -> list[str]:
    """Why the environment cannot run ``lock``; empty when it can.

    Packages the environment has beyond the lock are not differences: the
    agent uses only what its lock names.
    """
    return _asked("lock_differences", "the lock", CORE.encode(), lock.core.encode(), core.encode(),
                  *_packed(lock.packages), *_packed(current)).decode().splitlines()


def _lock_path(root: Path, name: str) -> Path:
    path = _asked("lock_path", repr(name), os.fsencode(root), name.encode(errors="replace"))
    return Path(os.fsdecode(path[:-1]))


def write_package_folder(folder: Path, store: Store, packages: Sequence[Package],
                         blobs: Sequence[Path] = ()) -> None:
    """Write ``packages``, every object of ``store`` and the files ``blobs`` as a package folder,
    which programs without Python also read: its ``agent.lock`` lists the packages, and
    ``store`` and ``blobs`` are laid out as in the agent home."""
    if missing := [package.name for package in packages if package.ref not in store]:
        raise ValueError("the store lacks the packages " + ", ".join(missing))
    folder.mkdir(parents=True, exist_ok=True)
    for source in blobs:
        admit_blob(source, folder)
    store.save(folder / "store")
    lock = Lock(core_version(), tuple(sorted(packages, key=lambda package: package.name)))
    (folder / "agent.lock").write_text(lock.text())


def _row(texts: Sequence[str]) -> bytes:
    """The texts as the kernel takes them, with a nought after each."""
    return b"".join(os.fsencode(text) + b"\0" for text in texts)


@contextmanager
def _offered() -> Iterator[bytes]:
    """The packages this environment contributes, in a package folder that lasts as long as they are asked for."""
    with TemporaryDirectory(prefix="elisa-agent.") as folder:
        store = Store()
        write_package_folder(Path(folder), store, installed(store))
        yield _row([folder])


def _mismatch(reasons: bytes) -> ValueError:
    return ValueError("this environment does not match the lock:\n  " + "\n  ".join(reasons.decode().splitlines()))


def create(root: Path, name: str) -> Lock:
    """Make agent ``name`` from every package this environment contributes."""
    path = _lock_path(root, name)
    with _offered() as folders:
        _asked("create_agent", f"agent {name}", os.fsencode(root), folders, name.encode())
    return Lock.read(path)


def install(root: Path, lock_path: Path, name: str) -> Lock:
    """Register agent ``name`` from a lock made elsewhere."""
    path = _lock_path(root, name)
    with _offered() as folders:
        if reasons := _asked("install_agent", lock_path, os.fsencode(root), folders, os.fsencode(lock_path), name.encode()):
            raise _mismatch(reasons)
    return Lock.read(path)


def instance_kernel() -> Kernel:
    """Load the kernel for a host launched by the named-agent launcher."""
    lock_file = os.environ.get("ELISA_AGENT_LOCK")
    store_directory = os.environ.get("ELISA_AGENT_STORE")
    if not lock_file or not store_directory:
        raise RuntimeError("launch the host with elisa-agent spawn")
    lock = Lock.read(Path(lock_file))
    store = Store.open(Path(store_directory))
    root = store.put(Composite("agent", lock.core, tuple(package.ref for package in lock.packages)))
    return Kernel(install_modules(store, root))


def spawn(root: Path, name: str, command: Sequence[str], *, resume: int | None = None) -> int:
    """Launch a host with fresh state or reopen an existing numbered instance."""
    _lock_path(root, name)
    about = f"agent {name}" if resume is None else f"agent {name} instance {resume}"
    with _offered() as folders:
        ended = _asked("host_agent", about, os.fsencode(root), folders, name.encode(), 0 if resume is None else resume or -1,
                       _row(command))
    if ended["reasons"]:
        raise _mismatch(ended["reasons"])
    return ended["status"]


def main(argv: Sequence[str] | None = None) -> int:
    """The command ``elisa-agent``, for the packages of this environment and its interpreter."""
    words, kernel = _row(sys.argv[1:] if argv is None else argv), native.required("homes")
    sys.stdout.flush()
    try:
        with _offered() if kernel.command_needs_packages(words) else nullcontext(b"") as folders:
            return kernel.run_command(words, os.fsencode(home()), folders, os.fsencode(sys.executable))
    except (OSError, RuntimeError, ValueError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
