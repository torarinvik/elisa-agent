"""Cross the same shared-library boundary from Elisa and CPython."""

import os
import subprocess
import sys
from pathlib import Path

import pytest

from nca.episodes import Expert, Session

HERE = Path(__file__).parent


def compile_object(source: str, directory: Path) -> Path:
    compiler = os.environ.get("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to run the native integration tests")
    target = directory / (source + ".o")
    subprocess.run([compiler, "-Wnever-leak=strict", "-fstrict-fp", "-emit", "obj",
                    "-o", target, HERE / (source + ".elisa")], check=True, timeout=20)
    return target


@pytest.fixture(scope="module")
def library(tmp_path_factory: pytest.TempPathFactory) -> Path:
    directory = tmp_path_factory.mktemp("experts")
    target = directory / "expert.so"
    obj = compile_object("expert", directory)
    subprocess.run(["cc", "-dynamiclib" if sys.platform == "darwin" else "-shared",
                    obj, "-o", target], check=True, timeout=10)
    return target


def test_standalone(library: Path) -> None:
    runtime = os.environ.get("ELISA_RUNTIME_OBJ")
    if not runtime:
        pytest.skip("set ELISA_RUNTIME_OBJ to link the standalone test")
    obj = compile_object("standalone", library.parent)
    program = library.parent / "standalone"
    subprocess.run(["cc", obj, runtime, "-ldl", "-lm", "-o", program], check=True, timeout=10)
    subprocess.run([program], cwd=library.parent, check=True, timeout=5)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_feedback_selection_and_budget(library: Path) -> None:
    expert = Expert(library, "source", "sink")
    session = Session([Expert(library.with_suffix(".missing"), "other", "sink"), expert, expert])
    result = session.run([bytes([i]) for i in range(1, 6)], input_type="source", output_type="sink",
                         capacity=1, confidence=0.4, budget=4, feedback=[0., 1., 1., 1., 1.])
    assert (result.spent, result.attempts, result.accepted) == (4, 4, 4)
    assert list(result.choices) == [1, 2, 2, 2, -1]
    assert [result.value(i) for i in range(5)] == [b"\x01", b"\x03", b"\x00", b"\x04", None]
    assert session.evidence(1) == (1, 0.)
    assert session.evidence(2) == (3, 3.)
    next_run = session.run([b"a"], input_type="source", output_type="sink",
                           capacity=2, confidence=1., budget=1, feedback=[-1.])
    assert next_run.choices[0] == 2 and next_run.value(-1) == b"a"
    assert session.evidence(2) == (3, 3.)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_episode_failure_preserves_evidence(library: Path) -> None:
    session = Session([Expert(library, "a", "b"), Expert(library.with_suffix(".missing"), "a", "b")])
    with pytest.raises(RuntimeError) as unavailable:
        session.run([b"a", b"b"], input_type="a", output_type="b", capacity=1,
                    confidence=0., budget=2, feedback=[0., 1.])
    assert session.evidence(0) == (0, 0.)
    assert getattr(unavailable.value, "code") == 3
    with pytest.raises(RuntimeError) as invalid:
        session.run([b"a"], input_type="a", output_type="b", capacity=1,
                    confidence=0., budget=2, feedback=[float("nan")])
    assert session.evidence(0) == (0, 0.)
    assert getattr(invalid.value, "code") == 2


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_response_validation_and_confidence(library: Path) -> None:
    session = Session([Expert(library, "a", "b", cost=2)])
    with pytest.raises(RuntimeError) as invalid:
        session.run([b"a", b"bc"], input_type="a", output_type="b", capacity=1,
                    confidence=0., budget=4, feedback=[0., 1.])
    assert getattr(invalid.value, "code") == 4
    assert session.evidence(0) == (0, 0.)
    result = session.run([b"a", b"b", b"c"], input_type="a", output_type="b", capacity=1,
                         confidence=0.75, budget=5, feedback=[0., 1., 1.])
    assert (result.spent, result.attempts, result.accepted) == (4, 2, 1)
    assert result.value(1) is None and list(result.choices) == [0, 0, -1]
    assert session.evidence(0) == (1, 0.)
