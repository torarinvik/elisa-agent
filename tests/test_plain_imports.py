"""The package loads neither NumPy nor PyTorch: whoever hands it numbers may use them, and nobody has to."""

from __future__ import annotations

import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROGRAM = '''
import importlib, pkgutil, sys

class Withheld:
    def find_spec(self, name, path=None, target=None):
        if name.partition(".")[0] in {"numpy", "torch"}:
            raise ModuleNotFoundError(f"{name} is withheld")

sys.meta_path.insert(0, Withheld())
import nca
# With kernels beside the sources, these are among the names.
names = [found.name for found in pkgutil.walk_packages(nca.__path__, "nca.") if not found.name.endswith("__main__")]
for name in names:
    importlib.import_module(name)
print(len(names))
'''


def test_every_module_loads_without_numpy_and_torch() -> None:
    ran = subprocess.run([sys.executable, "-c", PROGRAM], capture_output=True, text=True, timeout=120)
    assert ran.returncode == 0, ran.stderr
    assert int(ran.stdout) >= sum(path.name != "__main__.py" for path in (ROOT / "src" / "nca").rglob("*.py")) - 1


def test_no_source_names_them() -> None:
    """An import inside a function would only fail when it is called."""
    for path in (ROOT / "src").rglob("*.py"):
        for line in path.read_text().splitlines():
            assert line.split()[:2] not in (["import", "numpy"], ["import", "torch"], ["from", "numpy"], ["from", "torch"]), (path, line)


def test_the_package_requires_nothing() -> None:
    project = tomllib.loads((ROOT / "pyproject.toml").read_text())["project"]
    assert project["dependencies"] == [] and "optional-dependencies" not in project
