"""A packed retained case must see two fresh executions of its typed graph."""

import os
import subprocess
from array import array
from pathlib import Path

import pytest

from nca.episodes import GraphSession, Packed, PortExpert, PreparedGraph
from nca.retention.graph import GraphReplayVerdict, PreparedGraphReplay
from test_episodes import Declaration, compile_object, library as library, port_library as port_library

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")


def _composition(first: PortExpert, last: PortExpert, *, steps: int = 4, budget: int = 2,
                 scratch: int = 2) -> PreparedGraph:
    session = GraphSession([(Declaration("read", "source", "intermediate"), first),
                            (Declaration("join", "intermediate", "answer"), last)],
                           ["source"], ["answer"])
    handle = session.planner.type_handle
    session.planner.run(array("q", [handle("source")]), array("q", [1, handle("answer"), 3]))
    return session.prepare(0, steps=steps, output_type="answer", capacity=1, budget=budget,
                           confidence=1.0, scratch=bytearray(scratch))


def test_composed_replay_runs_without_cpython(port_library: Path) -> None:
    runtime = os.environ.get("ELISA_RUNTIME_OBJ")
    if not runtime:
        pytest.skip("set ELISA_RUNTIME_OBJ to link the standalone replay test")
    directory = port_library.parent
    obj = compile_object("graph_replay", directory)
    program = directory / "graph_replay"
    subprocess.run(["cc", obj, runtime, "-ldl", "-lm", "-o", program], check=True, timeout=10)
    subprocess.run([program], cwd=directory, check=True, timeout=5)


def test_indexed_composed_replay_runs_without_cpython(port_library: Path, tmp_path: Path) -> None:
    runtime = os.environ.get("ELISA_RUNTIME_OBJ")
    if not runtime:
        pytest.skip("set ELISA_RUNTIME_OBJ to link the standalone replay test")
    (tmp_path / port_library.name).symlink_to(port_library)
    obj = compile_object("indexed_graph_replay", tmp_path)
    program = tmp_path / "indexed_graph_replay"
    subprocess.run(["cc", obj, runtime, "-ldl", "-lm", "-o", program], check=True, timeout=10)
    subprocess.run([program], cwd=tmp_path, check=True, timeout=5)


def test_graph_replay_applies_fresh_priors_and_budgets_to_each_case(library: Path, port_library: Path) -> None:
    identity, mark = PortExpert(library, abi=1), PortExpert(port_library)
    current, candidate = _composition(mark, identity), _composition(identity, identity)
    replay = PreparedGraphReplay(current, candidate)
    ends = array("q", [1, 2, 3, 4])
    inputs, labels = Packed(b"ABCD", ends), Packed(b"@@CY", ends)
    baseline = b"\x01\x01\x00\x00"
    with pytest.raises(RuntimeError, match="before inspecting"):
        replay.outcomes()
    assert replay.gate(inputs, labels, baseline, max_losses=1) == GraphReplayVerdict(False, 2, 1, 1, 1)
    assert tuple(map(bytes, replay.outcomes())) == (b"\x01\x00\x00\x00", b"\x00\x00\x01\x00")
    assert replay.gate(inputs, labels, baseline, max_losses=2).accepted
    assert replay.gate(inputs, labels, bytes(4)) == GraphReplayVerdict(False, 0, 1, 1, 1)
    # Running the underlying prepared graph uses an aggregate budget. Replay
    # makes the budget available separately for every retained case.
    assert current.run(inputs).accepted == 1


def test_graph_replay_leaves_the_last_outcomes_on_a_late_failure(library: Path, port_library: Path) -> None:
    identity, mark = PortExpert(library, abi=1), PortExpert(port_library)
    replay = PreparedGraphReplay(_composition(mark, identity, steps=2, scratch=3),
                                 _composition(identity, identity, steps=2, scratch=3))
    labels = Packed(b"AB", array("q", [1, 2]))
    inputs = Packed(b"AB", array("q", [1, 2]))
    assert replay.gate(inputs, labels, b"\x01\x01").accepted
    before = tuple(map(bytes, replay.outcomes()))
    with pytest.raises(RuntimeError, match="InvalidResponse"):
        replay.gate(Packed(b"AXB", array("q", [2, 3])), labels, b"\x01\x01")
    assert tuple(map(bytes, replay.outcomes())) == before


def test_graph_replay_stops_for_an_expert_that_lacks_something(library: Path, tmp_path: Path) -> None:
    target = tmp_path / "lacking.so"
    subprocess.run(["cc", "-shared", compile_object("lacking", tmp_path), "-o", target], check=True, timeout=10)
    identity, lacking = PortExpert(library, abi=1), PortExpert(target, abi=1)
    replay = PreparedGraphReplay(_composition(identity, identity, steps=2, scratch=3),
                                 _composition(lacking, identity, steps=2, scratch=3))
    labels = Packed(b"AB", array("q", [1, 2]))
    assert replay.gate(labels, labels, b"\x01\x01").accepted
    with pytest.raises(RuntimeError, match="Unavailable"):
        replay.gate(Packed(b"AZ", array("q", [1, 2])), labels, b"\x01\x01")


def test_graph_replay_rejects_insufficient_per_case_budget_and_invalid_baseline(
        library: Path, port_library: Path) -> None:
    identity, mark = PortExpert(library, abi=1), PortExpert(port_library)
    replay = PreparedGraphReplay(_composition(mark, identity, steps=1),
                                 _composition(identity, identity, steps=1, budget=1))
    inputs = Packed(b"A", array("q", [1]))
    labels = Packed(b"A", array("q", [1]))
    with pytest.raises(RuntimeError) as baseline:
        replay.gate(inputs, labels, b"\x02")
    assert baseline.value.code == 2
    with pytest.raises(RuntimeError) as insufficient:
        replay.gate(inputs, labels, b"\x01")
    assert insufficient.value.code == 7
