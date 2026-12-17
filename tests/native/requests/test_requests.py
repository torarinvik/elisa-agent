"""Experts in separate libraries that ask each other, served by a native host."""

import os
import subprocess
import sys
from pathlib import Path

import pytest

from nca import native

HERE = Path(__file__).parent


@pytest.fixture(scope="module")
def toolchain() -> tuple[Path, Path]:
    compiler, runtime = os.environ.get("ELISA_STAGE1"), os.environ.get("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to run the native integration tests")
    return Path(compiler), Path(runtime)


@pytest.fixture(scope="module")
def experts(toolchain: tuple[Path, Path], tmp_path_factory: pytest.TempPathFactory) -> Path:
    directory = tmp_path_factory.mktemp("asking")
    for name in ("counter", "pair"):
        native.build_expert(toolchain[0], HERE / f"{name}.elisa", toolchain[1], directory / f"{name}.so")
    return directory


@pytest.mark.parametrize(("stage", "level"), [(0, "-O0"), (0, "-O2"), (1, "-O0"), (1, "-O2")])
def test_experts_ask_each_other_without_python(
        toolchain: tuple[Path, Path], experts: Path, stage: int, level: str) -> None:
    compiler, runtime = toolchain
    flags = native.compile_flags()
    if stage == 0:
        root, binary = os.getenv("ELISA_STAGE0_SOURCE_ROOT"), os.getenv("ELISACORE_BIN")
        if not root or not binary:
            pytest.skip("set ELISACORE_BIN and ELISA_STAGE0_SOURCE_ROOT to run the Stage0 host")
        compiler, flags = Path(binary), ()
        if level == "-O0":
            # The debug host contains its own arena but still references runtime
            # formatting helpers. A shared library keeps the two arenas separate.
            library = experts / "libelisacore.so"
            shared = "-dynamiclib" if sys.platform == "darwin" else "-shared"
            subprocess.run(["cc", shared, runtime, "-lm", "-o", library], check=True, timeout=10)
            runtime = library
        else:
            runtime = Path(root) / "runtime" / "profile_hooks.c"
    obj, program = experts / f"host{stage}{level}.o", experts / f"host{stage}{level}"
    subprocess.run([compiler, *flags, level, "-emit", "obj", "-o", obj, HERE / "host.elisa"],
                   check=True, timeout=60)
    subprocess.run(["cc", obj, runtime, "-ldl", "-lm", "-o", program], check=True, timeout=10)
    # Freed memory is overwritten, so a reply that did not outlive its sender is seen.
    environment = {**os.environ, "MallocScribble": "1", "MALLOC_PERTURB_": "85"}
    subprocess.run([program], cwd=experts, env=environment, check=True, timeout=20)


def test_request_host_permission_grants(tmp_path: Path) -> None:
    """Stage0 checks local grants separately from each function's declared effects."""
    compiler = os.environ.get("ELISACORE_BIN")
    if not compiler:
        pytest.skip("set ELISACORE_BIN to check the request host with Stage0")
    result = subprocess.run([compiler, "-O2", "-emit", "obj", "-o", tmp_path / "host.o", HERE / "host.elisa"],
                            check=True, capture_output=True, text=True, timeout=30)
    diagnostics = result.stdout + result.stderr
    assert "no explicit local effect grant" not in diagnostics, diagnostics
    assert "redundantly" not in diagnostics, diagnostics
