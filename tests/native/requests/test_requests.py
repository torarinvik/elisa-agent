"""Experts in separate libraries that ask each other, served by a native host."""

import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from nca import native
from standalone_runtime import STAGE0_PROGRAM, embedded_runtime

HERE = Path(__file__).parent


@pytest.fixture(scope="module")
def toolchain() -> tuple[Path, Path]:
    compiler, runtime = os.environ.get("ELISA_STAGE1"), os.environ.get("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to run the native integration tests")
    return Path(compiler), Path(runtime)


@pytest.fixture(scope="module", params=[0, 1], ids=["stage0-provider", "stage1-provider"])
def experts(request: pytest.FixtureRequest, toolchain: tuple[Path, Path],
            tmp_path_factory: pytest.TempPathFactory) -> Path:
    directory = tmp_path_factory.mktemp("asking")
    if request.param == 1:
        for name in ("counter", "pair"):
            native.build_expert(toolchain[0], HERE / f"{name}.elisa", toolchain[1], directory / f"{name}.so")
        return directory

    compiler = os.getenv("ELISACORE_BIN")
    if not compiler:
        pytest.skip("set ELISACORE_BIN to build the Stage0 providers")
    runtime = embedded_runtime(directory, "-O2")
    # Stage0 resolves the shared ABI beside the source and embeds the arena.
    for header in ("expert_requests.elisa", "request_turns.elisa"):
        shutil.copyfile(native.ABI / header, directory / header)
    shared = "-dynamiclib" if sys.platform == "darwin" else "-shared"
    for name in ("counter", "pair"):
        source, obj = directory / f"{name}.elisa", directory / f"{name}.o"
        shutil.copyfile(HERE / source.name, source)
        subprocess.run([compiler, "-O2", "-emit", "obj", "-o", obj, source], check=True, timeout=30)
        subprocess.run(["cc", shared, obj, runtime, "-lm", "-o", directory / f"{name}.so"],
                       check=True, timeout=10)
    return directory


@pytest.mark.parametrize(("stage", "level"), [(0, "-O0"), (0, "-O2"), (1, "-O0"), (1, "-O2")])
def test_experts_ask_each_other_without_python(
        toolchain: tuple[Path, Path], experts: Path, stage: int, level: str) -> None:
    compiler, runtime = toolchain
    flags: tuple[str, ...] = native.compile_flags()
    linking: tuple[str, ...] = ()
    if stage == 0:
        binary = os.getenv("ELISACORE_BIN")
        if not binary:
            pytest.skip("set ELISACORE_BIN to run the Stage0 host")
        compiler, runtime, flags, linking = Path(binary), embedded_runtime(experts, level), (), STAGE0_PROGRAM
    obj, program = experts / f"host{stage}{level}.o", experts / f"host{stage}{level}"
    subprocess.run([compiler, *flags, level, "-emit", "obj", "-o", obj, HERE / "host.elisa"],
                   check=True, timeout=60, env=native.object_environment())
    subprocess.run(["cc", *linking, obj, runtime, "-ldl", "-lm", "-o", program], check=True, timeout=10)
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


@pytest.mark.parametrize("stage", [0, 1])
def test_request_entry_roles_are_not_interchangeable(tmp_path: Path, stage: int) -> None:
    compiler = os.getenv("ELISACORE_BIN" if stage == 0 else "ELISA_STAGE1")
    if not compiler:
        pytest.skip(f"set the Stage{stage} compiler to check request entry types")
    flags = native.compile_flags() if stage else ()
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
        result = subprocess.run([compiler, *flags, "-O2", "-emit", "obj", "-o", obj, source],
                                capture_output=True, text=True, timeout=30)
        diagnostics = result.stdout + result.stderr
        if field == "resume":
            assert result.returncode == 0 and obj.is_file(), diagnostics
        else:
            assert result.returncode != 0 and not obj.exists(), diagnostics
            assert "RequestResume" in diagnostics or "selected@" in diagnostics, diagnostics
