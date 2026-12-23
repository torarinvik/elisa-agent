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

import argparse
import os
import sys
from array import array
from collections.abc import Sequence
from dataclasses import dataclass
from importlib import metadata
from itertools import accumulate
from pathlib import Path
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
            "Lock": (ValueError, "is not an elisa-agent lock of version 1")}[error.variant]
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
    if configured := os.environ.get("ELISA_AGENT_HOME"):
        return Path(configured)
    if elisapkg := os.environ.get("ELISAPKG_HOME"):
        return Path(elisapkg) / "agent"
    return Path.home() / ".elisapkg" / "agent"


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


def _check(lock: Lock, root: Path) -> None:
    """Refuse a lock this environment cannot run, and keep its objects."""
    store = Store()
    found = differences(lock, installed(store), core_version())
    if found:
        raise ValueError("this environment does not match the lock:\n  " + "\n  ".join(found))
    _save(store, root)


def _save(store: Store, root: Path) -> None:
    root.mkdir(mode=0o700, parents=True, exist_ok=True)
    (root / "store").mkdir(mode=0o700, exist_ok=True)
    store.save(root / "store")


def _register(root: Path, name: str, lock: Lock) -> None:
    _asked("register", f"agent {name}", os.fsencode(root), name.encode(), lock.text().encode())


def create(root: Path, name: str) -> Lock:
    """Make agent ``name`` from every package this environment contributes."""
    _lock_path(root, name)
    store = Store()
    lock = Lock(core_version(), installed(store))
    _save(store, root)
    _register(root, name, lock)
    return lock


def install(root: Path, lock_path: Path, name: str) -> Lock:
    """Register agent ``name`` from a lock made elsewhere."""
    _lock_path(root, name)
    lock = Lock.read(lock_path)
    _check(lock, root)
    _register(root, name, lock)
    return lock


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
    lock_path = _lock_path(root, name)
    if not lock_path.exists():
        raise ValueError(f"agent {name} does not exist")
    _check(Lock.read(lock_path), root)
    if resume is not None and resume < 1:
        raise ValueError(f"agent {name} has no instance {resume}")
    about = f"agent {name}" if resume is None else f"agent {name} instance {resume}"
    arguments = b"".join(os.fsencode(part) + b"\0" for part in command)
    return _asked("run_host", about, os.fsencode(root), name.encode(), resume or 0, arguments)


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="elisa-agent", description="Manage named agents.")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("packages", help="list the expert packages this environment contributes")
    commands.add_parser("list", help="list the agents in the agent home")
    adding = commands.add_parser("add", help="install an expert package from the index")
    adding.add_argument("package", metavar="NAME[@VERSION]")
    adding.add_argument("--with", dest="wanted", action="append", default=[], metavar="BLOB",
                        help="also fetch this optional blob (repeatable)")
    creating = commands.add_parser("create", help="make an agent from the installed packages")
    creating.add_argument("name")
    exporting = commands.add_parser("export", help="print an agent's lock")
    exporting.add_argument("name")
    installing = commands.add_parser("install", help="register an agent from a lock file")
    installing.add_argument("lock", type=Path)
    installing.add_argument("--name", required=True)
    spawning = commands.add_parser("spawn", help="run a host program as a new instance")
    spawning.add_argument("name")
    spawning.add_argument("host", nargs=argparse.REMAINDER, metavar="-- COMMAND ...")
    resuming = commands.add_parser("resume", help="run a host with an existing instance’s state")
    resuming.add_argument("name")
    resuming.add_argument("instance", type=int)
    resuming.add_argument("host", nargs=argparse.REMAINDER, metavar="-- COMMAND ...")
    return parser


def _run(arguments: argparse.Namespace, root: Path) -> int:
    if arguments.command == "packages":
        for package in installed(Store()):
            print(f"{package.name}  {package.distribution} {package.version}  {package.ref}")
    elif arguments.command == "list":
        for name in _asked("agent_names", root, os.fsencode(root)).decode().split("\0")[:-1]:
            print(f"{name}  {len(Lock.read(_lock_path(root, name)).packages)} packages")
    elif arguments.command == "add":
        from nca import catalog
        name, _, version = arguments.package.partition("@")
        record = catalog.add(root, name, version or None, arguments.wanted)
        print(f"added {record['name']} {record['version']} at {record['code']['commit'][:12]}")
        for line in catalog.notices(record):
            print(f"  {line}")
    elif arguments.command == "create":
        lock = create(root, arguments.name)
        print(f"created agent {arguments.name} with {len(lock.packages)} packages")
    elif arguments.command == "export":
        sys.stdout.write(_lock_path(root, arguments.name).read_text())
    elif arguments.command == "install":
        lock = install(root, arguments.lock, arguments.name)
        print(f"installed agent {arguments.name} with {len(lock.packages)} packages")
    else:
        host = arguments.host[1:] if arguments.host[:1] == ["--"] else arguments.host
        if not host:
            raise ValueError(f"{arguments.command} needs a host program after --")
        return spawn(root, arguments.name, host, resume=getattr(arguments, "instance", None))
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    arguments = _parser().parse_args(argv)
    try:
        return _run(arguments, home())
    except (OSError, RuntimeError, ValueError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
