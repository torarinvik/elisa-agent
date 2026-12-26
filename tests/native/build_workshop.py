"""A place to run the program that builds native code, with a compiler and a linker that only note what they are asked."""

import os
import re
import subprocess
import sys
import sysconfig
from pathlib import Path

import pytest

from nca import native

RUNTIME = "runtime.o"
FAILING = "fails.elisa"
COMPILER = f"""#!/bin/sh
# Names the files that a source is made of, or notes its words and what it finds changed and writes what a compiler would.
files() {{ printf '%s\\n' "$1"; for part in $(sed -n 's/^include "\\(.*\\)"$/\\1/p' "$1"); do files "$(dirname "$1")/$part"; done; }}
case " $* " in *" -emit deps "*) for source; do :; done; files "$source"; exit 0 ;; esac
# One note is one write, since several of these may run at once, and a shell's own printf writes each line by itself.
note() {{ printf '%s\\n' "$@" > "$NOTED.$$"; cat "$NOTED.$$" >> "$NOTED"; }}
first=
[ -n "$PYTHON_BIN$ELISA_STAGE1_PIC" ] && first="python=$PYTHON_BIN pic=$ELISA_STAGE1_PIC"
note ${{first:+"$first"}} "$@" ---
echo "$ELISA_STAGE1_OBJECT_CACHE_DIR" >> "$NOTED.objects"
while [ $# -gt 1 ]; do [ "$1" = -o ] && product=$2; shift; done
printf replacement > "$product"
name=$(basename "$1")
case "$product" in *.o) exit 0 ;; esac
# With a number in MEETING, this waits until so many of these run, and refuses where they never do.
if [ -n "$MEETING" ]; then
    echo "$name begins"; echo $$ >> "$NOTED.running"
    tries=0
    while [ "$(wc -l < "$NOTED.running")" -lt "$MEETING" ]; do tries=$((tries + 1)); [ $tries -gt 200 ] && exit 5; sleep .05; done
    echo "$name ends"
fi
[ "$name" = {FAILING} ] && exit 3
[ "$name" = slow.elisa ] && echo started && exec sleep 30
# With a pipe in HELD, this waits for a line in it.
[ -n "$HELD" ] && echo started && read -r _ < "$HELD" && printf held > "$product"
printf stub > "$(dirname "$product")/${{name%.elisa}}.pyi"
"""
LINKER = """#!/bin/sh
printf '%s\\n' cc "$@" --- > "$NOTED.$$"
cat "$NOTED.$$" >> "$NOTED"
while [ $# -gt 1 ]; do shift; done
[ "$(basename "$1")" = fails.so ] && exit 4
printf library > "$1"
"""
LEARN_INTERFACES = re.findall(
    r'^            "(\S+\.elisa)"', (Path(native.__file__).parent / "building/tools.elisa.inc").read_text(), re.MULTILINE)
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
        # The compiler's own program lies where the one that starts it belongs to it.
        self.product = folder / "bin/elisac-stage1"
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

    def install(self, version: str) -> None:
        """Makes the compiler one whose version can be told, without which nothing is kept."""
        self.product.parent.mkdir(exist_ok=True)
        self.product.write_text(version)

    def calls(self) -> list[list[str]]:
        return [call.split("\n") for call in self.noted.read_text().split("\n---\n") if call]

    def built(self) -> list[str]:
        """The sources compiled, in the order of their compilation."""
        return [Path(call[-1]).name for call in self.calls() if "cc" not in call]

    def files(self) -> dict[str, bytes]:
        return {str(path.relative_to(self.package)): path.read_bytes() for path in self.package.rglob("*") if path.is_file()}

    def running(self) -> list[int]:
        """The compilers that met others and still run, by the numbers of their processes."""
        return [number for number in map(int, Path(f"{self.noted}.running").read_text().split()) if _runs(number)]

    def start(self, *further: str, **changes: str) -> subprocess.Popen[str]:
        """A build of the whole package that goes on by itself, in an environment with changes."""
        words = ("--compiler", str(self.compiler), "--runtime", str(self.runtime), "--package", self.package.name, *further)
        return subprocess.Popen([sys.executable, "-m", "nca.native", *words], env=self.environment | changes,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


def _runs(number: int) -> bool:
    try:
        os.kill(number, 0)
    except ProcessLookupError:
        return False
    return True


KERNEL = "# kernel fixture\nexport pymodule {}:\n    fn run\n"
EXPERT = "export fn nca_step_v{}(\n"


def built_workshop(folder: Path) -> Workshop:
    if not native.BUILDER.is_file():
        pytest.skip("needs the program that builds native code: make -C src/nca/native/building")
    return Workshop(folder)


def learn_sources(tmp_path: Path) -> Path:
    learn = tmp_path / "learn"
    for name in LEARN_INTERFACES:
        (learn / name).parent.mkdir(parents=True, exist_ok=True)
        (learn / name).touch()
    return learn
