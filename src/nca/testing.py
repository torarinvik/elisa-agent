"""A pytest plugin for the core's tests and those of its packages: ``pytest_plugins = ["nca.testing"]`` in ``conftest.py``.

Tests of native code read the compiler from ``ELISA_STAGE1`` and its run-time object from ``ELISA_RUNTIME_OBJ``. Where
these are unset, the plugin sets them to the installed compiler (``nca.native.toolchain``). The end of a run says how
many tests were skipped and why, so that a run without a compiler does not pass for a whole one.
"""

from __future__ import annotations

import os
from collections import Counter
from typing import TYPE_CHECKING

from . import native

if TYPE_CHECKING:
    import pytest


def missing_tools() -> list[str]:
    """What tests of native code need and the environment does not name, each with what would provide it."""
    missing = []
    try:
        native.tools()
    except RuntimeError as error:
        missing.append(str(error))
    if not os.environ.get(native.LEARN_SOURCES):
        missing.append(f"no Elisa Learn sources: set {native.LEARN_SOURCES} to their folder")
    return missing


def pytest_configure(config: pytest.Config) -> None:
    # Native programs include Elisa Learn's sources. Without them a compiler would turn skipped tests into failed ones.
    if os.environ.get(native.LEARN_SOURCES) and native.BUILDER.is_file():
        os.environ.update(native.toolchain())


def pytest_terminal_summary(terminalreporter: pytest.TerminalReporter) -> None:
    skipped = terminalreporter.stats.get("skipped", [])
    if not skipped:
        return
    reasons = Counter(report.longrepr[2].removeprefix("Skipped: ") if isinstance(report.longrepr, tuple)
                      else str(report.longrepr) for report in skipped)
    terminalreporter.section(f"{len(skipped)} skipped")
    for reason, count in reasons.most_common():
        terminalreporter.line(f"{count:5} {reason}")
    for tool in missing_tools():
        terminalreporter.line(tool)
