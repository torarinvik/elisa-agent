"""Locks of named agents, written in Python: what the tests compare the kernel with."""

from __future__ import annotations

import json
from collections.abc import Sequence

from nca.agents import CORE, Lock, Package


def text(lock: Lock) -> str:
    data = {"elisa-agent-lock": 1, "core": {"name": CORE, "version": lock.core},
            "packages": [vars(package) for package in lock.packages]}
    return json.dumps(data, indent=2) + "\n"


def differences(lock: Lock, current: Sequence[Package], core: str) -> list[str]:
    """Why the environment cannot run ``lock``; empty when it can.

    Packages the environment has beyond the lock are not differences: the
    agent uses only what its lock names.
    """
    found = [] if lock.core == core else [f"core {CORE} is {core}, the lock needs {lock.core}"]
    present = {package.name: package for package in current}
    for wanted in lock.packages:
        have = present.get(wanted.name)
        if have is None:
            found.append(f"package {wanted.name} ({wanted.distribution} {wanted.version}) "
                         "is not installed")
        elif (have.distribution, have.version) != (wanted.distribution, wanted.version):
            found.append(f"package {wanted.name} is {have.distribution} {have.version}, "
                         f"the lock needs {wanted.distribution} {wanted.version}")
        elif have.ref != wanted.ref:
            found.append(f"package {wanted.name} gives {have.ref}, the lock needs {wanted.ref}")
    return found
