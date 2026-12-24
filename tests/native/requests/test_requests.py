"""Experts in separate libraries that ask each other, served by a native host."""

import os
import subprocess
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


@pytest.mark.parametrize("level", ["-O0", "-O2"])
def test_experts_ask_each_other_without_python(toolchain: tuple[Path, Path], experts: Path, level: str) -> None:
    compiler, runtime = toolchain
    obj, program = experts / f"host{level}.o", experts / f"host{level}"
    subprocess.run([compiler, *native.compile_flags(), level, "-emit", "obj", "-o", obj, HERE / "host.elisa"],
                   check=True, timeout=60, env=native.object_environment())
    subprocess.run(["cc", obj, runtime, "-ldl", "-lm", "-o", program], check=True, timeout=10)
    # Freed memory is overwritten, so a reply that did not outlive its sender is seen.
    environment = {**os.environ, "MallocScribble": "1", "MALLOC_PERTURB_": "85"}
    subprocess.run([program], cwd=experts, env=environment, check=True, timeout=20)


def test_request_host_permission_grants(tmp_path: Path) -> None:
    """Local grants are checked separately from each function's declared effects."""
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to check the request host's grants")
    result = subprocess.run([compiler, *native.compile_flags(), "-O2", "-emit", "obj", "-o", tmp_path / "host.o",
                             HERE / "host.elisa"], check=True, capture_output=True, text=True, timeout=30)
    diagnostics = result.stdout + result.stderr
    assert "no explicit local effect grant" not in diagnostics, diagnostics
    assert "redundantly" not in diagnostics, diagnostics


def test_request_entry_roles_are_not_interchangeable(tmp_path: Path) -> None:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to check request entry types")
    host = HERE.parents[2] / "src/nca/native/requests/foreign_requests.elisa.inc"
    source = tmp_path / "callbacks.elisa"
    for field in ("resume", "cancel"):
        source.write_text(f'''@link_name("dlsym")
extern lookup_symbol(library: void&, name: cstr) -> void&?
include "{host}"
def selected(actions: RequestActions) -> RequestResume:
    actions.{field}
''')
        obj = tmp_path / f"{field}.o"
        result = subprocess.run([compiler, *native.compile_flags(), "-O2", "-emit", "obj", "-o", obj, source],
                                capture_output=True, text=True, timeout=30)
        diagnostics = result.stdout + result.stderr
        if field == "resume":
            assert result.returncode == 0 and obj.is_file(), diagnostics
        else:
            assert result.returncode != 0 and not obj.exists(), diagnostics
            assert "RequestResume" in diagnostics or "selected@" in diagnostics, diagnostics
