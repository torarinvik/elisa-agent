"""Elisa programs learn programs and models of values from examples, keep them and use them in a kernel (§20.22, §36, §45.6)."""
from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest

from nca import native

HERE = Path(__file__).parent

LIBRARY = """
include "expert_abi.elisa"

def answered(storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8], confidence: mutable f64&) -> i64 can[Abort.Panic]:
    confidence[0] <- 1.0
    output[0] <- {answer}
    1

def described(output: mutable view[u8]) -> i64 can[Abort.Panic, Memory.Allocate]:
    contract: ManifestContract = ManifestContract{{inputs: [{inputs}], output: "{output}", slots: []}}
    Manifests::written(ExpertManifest{{identity: "example.{name}", version: "1", contract: contract, costs: ManifestCosts{{cost: 1.0, calls: [], expected: null}}, effects: [{effects}], entries: [{entries}]}}, output)

export fn nca_step_v2(storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8], confidence: mutable f64&) -> i64 = answered
export fn nca_manifest_v1(output: mutable view[u8]) -> i64 = described
"""

# What the input of a turn must have been.
WITNESS = """
def inverse(storage: view[u8], starts: view[i64], stops: view[i64], goals: mutable view[u8], ends: mutable view[i64]) -> i64 can[Abort.Panic]:
    return -1 if stops[0] - starts[0] != 1 or goals.len < 1
    goals[0] <- storage[starts[0]] ^ 1
    ends[0] <- 1
    1

export fn nca_witness_v1(storage: view[u8], starts: view[i64], stops: view[i64], goals: mutable view[u8], ends: mutable view[i64]) -> i64 = inverse
"""

FIRST, SECOND = "storage[starts[0]]", "storage[starts[1]]"
STEP = '"nca_step_v2"'
SUM = {"name": "sum", "inputs": '"example.byte", "example.byte"', "output": "example.byte", "answer": f"{FIRST} + {SECOND}",
       "effects": "", "entries": STEP}
TURN = {"name": "turn", "inputs": '"example.byte"', "output": "example.byte", "answer": f"{FIRST} ^ 1", "effects": "", "entries": STEP}
BOX = {"name": "box", "inputs": '"?a"', "output": "box[?a]", "answer": FIRST, "effects": "", "entries": STEP}
DOES = {"name": "does", "inputs": '"example.byte", "example.byte"', "output": "box[example.byte]",
        "answer": f"{FIRST} + ({SECOND} ^ 1)", "effects": '"io"', "entries": STEP}


def folder(at: Path, experts: list[tuple[dict[str, str], str]]) -> Path:
    compiler, runtime = os.environ.get("ELISA_STAGE1"), os.environ.get("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to run the native integration tests")
    at.mkdir()
    for terms, more in experts:
        source = at / f"{terms['name']}.elisa"
        source.write_text(LIBRARY.format(**terms) + more)
        native.build_expert(Path(compiler), source, Path(runtime), at / f"{terms['name']}.so")
    return at


def finished(name: str, at: Path, level: str, *arguments: Path) -> int:
    """How a program of this folder ends."""
    program = at / name
    subprocess.run([os.environ["ELISA_STAGE1"], *native.compile_flags(), level, "-emit", "obj", "-o", program.with_suffix(".o"),
                    HERE / f"{name}.elisa"], check=True, timeout=120, env=native.object_environment())
    subprocess.run(["cc", program.with_suffix(".o"), os.environ["ELISA_RUNTIME_OBJ"], "-lm", "-ldl", "-o", program], check=True, timeout=30)
    return subprocess.run([program, *arguments], timeout=60).returncode


@pytest.mark.parametrize("level", ("-O0", "-O2"))
def test_programs_are_learned_kept_and_used_without_python(tmp_path: Path, level: str) -> None:
    plain = folder(tmp_path / "plain", [(SUM, ""), (TURN, ""), (BOX, ""), (DOES, "")])
    guided = folder(tmp_path / "guided", [(SUM, ""), ({**TURN, "entries": f'{STEP}, "nca_witness_v1"'}, WITNESS)])
    assert finished("learned", tmp_path, level, plain, guided) == 0


@pytest.mark.parametrize("level", ("-O0", "-O2"))
def test_models_are_learned_kept_and_used_without_python(tmp_path: Path, level: str) -> None:
    if not os.environ.get("ELISA_STAGE1") or not os.environ.get("ELISA_RUNTIME_OBJ"):
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to run the native integration tests")
    assert finished("models", tmp_path, level) == 0
