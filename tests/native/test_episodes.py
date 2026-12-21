"""Cross the same shared-library boundary from Elisa and CPython."""

import gc
import itertools
import os
import subprocess
import sys
from array import array
from dataclasses import replace
from pathlib import Path
from typing import Never, Sequence
from unittest.mock import patch
from weakref import ref

import pytest

from nca import native
from nca.abi import Contract, Manifest as RuleManifest
from nca.episodes import Expert, GraphSession, Packed, PlannedSession, PortExpert, PreparedChain, PreparedComputedMap, PreparedGraph, PreparedSequenceMap, Result, Session, Workspace
from nca.learning.native_search import NativeEnumeration, NativeWitnessLibrary
from standalone_runtime import embedded_runtime, planner_project

HERE = Path(__file__).parent


def compile_object(source: str, directory: Path) -> Path:
    compiler = os.environ.get("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to run the native integration tests")
    target = directory / (source + ".o")
    # The standalone graph includes both the planner and the graph runtime.
    timeout = 30 if source == "graph" else 20
    subprocess.run([compiler, *native.compile_flags(), "-emit", "obj",
                    "-o", target, HERE / (source + ".elisa")], check=True, timeout=timeout)
    return target


@pytest.mark.parametrize("source", ["branching", "horizon", "adaptive", "causal", "delayed_feedback", "policy_versions", "rolling_prefix", "goal_model", "planning"])
@pytest.mark.parametrize("stage", [0, 1])
@pytest.mark.parametrize("level", ["-O0", "-O2"])
def test_native_planner(tmp_path: Path, capfd: pytest.CaptureFixture[str], source: str, stage: int, level: str) -> None:
    variable = "ELISACORE_BIN" if stage == 0 else "ELISA_STAGE1"
    compiler = os.getenv(variable)
    if not compiler:
        pytest.skip(f"set {variable} for the standalone planner")
    entry = HERE / (source + ".elisa")
    command = [compiler]
    project = stage == 0 and source in ("goal_model", "planning")
    if project:
        command.extend(planner_project(tmp_path, entry))
        runtime = embedded_runtime(tmp_path, level)
    else:
        installed = os.getenv("ELISA_RUNTIME_OBJ")
        if not installed:
            pytest.skip("set ELISA_RUNTIME_OBJ for the standalone planner")
        runtime = Path(installed)
    flags = ("-fstrict-fp",) if stage == 0 else native.compile_flags()
    if stage == 0 and source == "causal":
        flags += ("-I", os.environ[native.LEARN_SOURCES])
    obj = tmp_path / (source + ".o")
    command.extend([*flags, level, "-emit", "obj", "-o", str(obj)])
    if not project:
        command.append(str(entry))
    subprocess.run(command, check=True, timeout=30)
    if source in ("causal", "delayed_feedback"):
        diagnostics = capfd.readouterr().err
        assert "no explicit local effect grant" not in diagnostics, diagnostics
    program = tmp_path / source
    subprocess.run(["cc", obj, runtime, "-lm", "-o", program], check=True, timeout=10)
    subprocess.run([program], cwd=tmp_path, check=True, timeout=5)


@pytest.fixture(scope="module")
def library(tmp_path_factory: pytest.TempPathFactory) -> Path:
    directory = tmp_path_factory.mktemp("experts")
    target = directory / "expert.so"
    obj = compile_object("expert", directory)
    subprocess.run(["cc", "-dynamiclib" if sys.platform == "darwin" else "-shared",
                    obj, "-o", target], check=True, timeout=10)
    return target


def test_standalone(library: Path) -> None:
    source = "standalone"
    runtime = os.environ.get("ELISA_RUNTIME_OBJ")
    if not runtime:
        pytest.skip("set ELISA_RUNTIME_OBJ to link the standalone test")
    obj = compile_object(source, library.parent)
    program = library.parent / source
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


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_packed_spans_match_messages(library: Path) -> None:
    session = Session([Expert(library, "a", "b")])
    batch = Packed(b"abcdef", array("q", [1, 3, 6]))
    result = session.run(batch, input_type="a", output_type="b", capacity=3,
                         confidence=0., budget=3, feedback=array("d", [1., 1., 0.]))
    assert [result.value(i) for i in range(3)] == [b"a", b"\x03", b"g"]
    for offsets in ([1, 1, 6], [-1, 3, 6], [1, 3, 5], [1, 3, 7], [2, 1, 6]):
        with pytest.raises(RuntimeError) as invalid:
            session.run(Packed(batch.data, array("q", offsets)), input_type="a",
                        output_type="b", capacity=3, confidence=0., budget=3,
                        feedback=[0., 0., 0.])
        assert getattr(invalid.value, "code") == 2
    assert session.evidence(0) == (3, 2.)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_workspace_resets_rejected_slots(library: Path) -> None:
    session = Session([Expert(library, "a", "b")])
    buffers = Workspace(1, 1)
    first = session.run([b"a"], input_type="a", output_type="b", capacity=1, confidence=0.,
                        budget=1, feedback=[-1.], workspace=buffers)
    assert first.value(0) == b"a"
    second = session.run([b"b"], input_type="a", output_type="b", capacity=1, confidence=0.,
                         budget=0, feedback=[-1.], workspace=buffers)
    assert second.storage is first.storage
    assert second.value(0) is None and second.choices[0] == -1
    with pytest.raises(ValueError, match="workspace"):
        session.run([b"b"], input_type="a", output_type="b", capacity=2, confidence=0.,
                    budget=1, feedback=[-1.], workspace=buffers)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_episode_accounting_exhaustive(library: Path) -> None:
    """Compare §20.24 with every length-three feedback stream on two registrations."""
    messages = [b"\x01", b"\x02", b"\x04"]
    for costs, budget, rewards in itertools.product(
            [(1, 1), (2, 1), (1, 3)], range(6), itertools.product((-1., 0., 1.), repeat=3)):
        session = Session([Expert(library, "a", "b", cost=c) for c in costs])
        result = session.run(messages, input_type="a", output_type="b", capacity=1,
                             confidence=0.6, budget=budget, feedback=rewards)
        counts = [0, 0]
        sums = [0., 0.]
        spent = attempts = accepted = previous = 0
        for step, reward in enumerate(rewards):
            eligible = [i for i, price in enumerate(costs) if spent + price <= budget]
            if not eligible:
                assert result.choices[step] == -1 and result.value(step) is None
                continue
            beliefs = [(1. + sums[i]) / (1 + counts[i]) for i in range(2)]
            selected = max(eligible, key=lambda i: beliefs[i] / costs[i])
            assert result.choices[step] == selected
            spent += costs[selected]
            attempts += 1
            if beliefs[selected] >= 0.6:
                accepted += 1
                previous ^= messages[step][0]
                assert result.value(step) == bytes([previous])
                if reward >= 0:
                    counts[selected] += 1
                    sums[selected] += reward
            else:
                assert result.value(step) is None
        assert (result.spent, result.attempts, result.accepted) == (spent, attempts, accepted)
        assert [session.evidence(i) for i in range(2)] == list(zip(counts, sums))
        assert sum(counts) <= accepted <= attempts <= spent <= budget


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_exact_signed_budget_boundary(library: Path) -> None:
    limit = 2**63 - 1
    for price in (limit, limit - 1, limit // 2, limit // 2 + 1):
        session = Session([Expert(library, "a", "b", cost=price)])
        result = session.run([b"a"] * 3, input_type="a", output_type="b", capacity=1,
                             confidence=0., budget=limit, feedback=[-1.] * 3)
        expected = limit // price
        assert result.attempts == expected and result.spent == expected * price
        assert result.choices[expected] == -1


def test_discover_native_manifests(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    from importlib import metadata

    from nca.episodes import Manifest, discover, provides

    expert = Expert(tmp_path / "unloaded.so", "a", "b")
    with pytest.raises(ValueError, match="ABI"):
        Manifest("example", "1", expert, frozenset(), abi=2)
    with pytest.raises(ValueError, match="cost"):
        Manifest("example", "1", Expert(expert.library, "a", "b", cost=0), frozenset())

    declaration = Manifest("example", "1", expert, frozenset({"write"}))

    @provides(declaration)
    def provider() -> None:
        raise AssertionError("discovery must not install the package")

    entries = [metadata.EntryPoint(name="first", value="example:provider", group="nca.packages")]
    monkeypatch.setattr(metadata, "entry_points", lambda group: entries if group == "nca.packages" else [])
    monkeypatch.setattr(metadata.EntryPoint, "load", lambda self: provider)
    with pytest.raises(LookupError):
        discover("absent")
    with pytest.raises(PermissionError):
        discover("first")
    assert discover("first", allow=frozenset({"write"})) == {"example": declaration}
    entries.append(metadata.EntryPoint(name="second", value="test:provider", group="nca.packages"))
    with pytest.raises(ValueError, match="duplicate native expert"):
        discover(allow=frozenset({"write"}))



def test_discover_native_ports(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    from importlib import metadata

    from nca.registration import implements, ports

    port = PortExpert(tmp_path / "unloaded.so", cost=3, abi=1)
    with pytest.raises(TypeError):
        implements({"": port})
    with pytest.raises(TypeError):
        implements({"example.reverse": tmp_path / "unloaded.so"})  # type: ignore[dict-item]

    @implements({"example.reverse": port})
    def provider() -> None:
        raise AssertionError("discovery must not install the package")

    with pytest.raises(ValueError, match="already"):
        implements({"example.other": port})(provider)
    entries = [metadata.EntryPoint(name="first", value="example:provider", group="nca.packages")]
    monkeypatch.setattr(metadata, "entry_points", lambda group: entries if group == "nca.packages" else [])
    monkeypatch.setattr(metadata.EntryPoint, "load", lambda self: provider)
    with pytest.raises(LookupError):
        ports("absent")
    assert ports("first") == ports() == {"example.reverse": port}
    entries.append(metadata.EntryPoint(name="second", value="test:provider", group="nca.packages"))
    with pytest.raises(ValueError, match="two native ports"):
        ports()


class Declaration:
    def __init__(self, name: str, source: str | tuple[str, ...], target: str) -> None:
        inputs = (source,) if isinstance(source, str) else source
        self.manifest = RuleManifest(name, "1", Contract(inputs, target))

    @property
    def identity(self) -> str:
        return self.manifest.ref

    def invoke(self, *args: object, **kwargs: object) -> Never:
        raise AssertionError("a packed witness must dispatch through the native ABI")


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_planned_episode_executes_packed_catalog_rows(library: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    entries = [
        (Declaration("direct", "a", "c"), Expert(library, "a", "c", 4)),
        (Declaration("first", "a", "b"), Expert(library, "a", "b")),
        (Declaration("second", "b", "d"), Expert(library, "b", "d")),
        (Declaration("cheaper", "b", "c"), Expert(library, "b", "c")),
    ]
    session = PlannedSession(entries, ["a", "b", "c", "d", "unavailable"])
    handle = session.planner.type_handle
    given = array("q", [handle("a")] * 4)
    requests = array("q", [1, handle("c"), 3, 2, handle("d"), 3,
                            3, handle("a"), 1, 4, handle("unavailable"), 3])
    session.planner.run(given, requests)

    def reject(index: int) -> Never:
        raise AssertionError(f"planner decoded row {index} into a Python plan")

    monkeypatch.setattr(session.planner, "result", reject)
    packed = Packed(b"xy", array("q", [1, 2]))
    def execute(row: int, target: str, budget: int, feedback: Sequence[float] = (-1.0, -1.0)) -> Result:
        return session.run(row, packed, input_type="a", output_type=target, capacity=1,
                           budget=budget, confidence=1., feedback=feedback)

    # Shallow search selects the direct edge, although the longer path costs less.
    blocked = execute(0, "c", 3)
    assert (blocked.spent, blocked.attempts, blocked.accepted) == (0, 0, 0)
    direct = execute(0, "c", 4, (1., -1.))
    assert (direct.spent, direct.attempts, direct.accepted) == (4, 1, 1)
    assert list(direct.choices) == [0, -1]
    assert session.evidence(0) == (1, 1.)
    chain = execute(1, "d", 4)
    assert (chain.spent, chain.attempts, chain.accepted) == (4, 4, 2)
    assert list(chain.choices) == [2, 2]
    assert session.evidence(2) == (0, 0.)
    identity = execute(2, "a", 0)
    assert (identity.spent, identity.attempts, identity.accepted) == (0, 0, 2)
    assert [identity.value(i) for i in range(2)] == [b"x", b"y"]
    assert list(execute(3, "unavailable", 99).lengths) == [0, 0]
    with pytest.raises(RuntimeError):
        execute(1, "c", 4)
    with pytest.raises(RuntimeError):
        execute(2, "a", 0, (1., 1.))
    with pytest.raises(ValueError):
        PlannedSession([(Declaration("wrong", "a", "c"), entries[1][1])], ["a"])


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
@pytest.mark.parametrize(("row", "code"), [
    ([-1, 0, 1, 0, 0, 1, 1], 1),
    ([-1, 0, 1, 0, 0, 1], 1),
    ([-1, 0, 1, 0, 1, 1, 0], 1),
    ([-1, 0, 1, 1, 0, 1, 0], 1),
    ([-1, 0, 1, 0, -2, 2, 1, 0, 0, 0], 6),
    ([-1, 0, 1, 0, 0, 2, 0, 0], 6),
])
def test_packed_route_rejects_invalid_edges_before_loading(row: list[int], code: int) -> None:
    kernel = native.load("episodes")
    assert kernel is not None
    paths = b"/not-present/native-expert.so\0"
    columns = array("q", [len(paths), 0, 1, 1])
    options = dict(input_type=0, output_type=1, capacity=1, budget=2, confidence=1.)
    counts, rewards = array("q", [0]), array("d", [0.])
    with pytest.raises(kernel.EpisodeError) as failed:
        kernel.run_witness(array("q"), bytearray(), array("q", [0]), array("q", row),
                           1, paths, columns, counts, rewards, options, [b"a"], b"", array("q"), [1.],
                           bytearray(1), array("q", [0]), array("q", [-1]), array("q", [0, 0, 0]))
    assert failed.value.code == code
    assert counts[0] == 0 and rewards[0] == 0.


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_prepared_chains_match_planned_runs_and_outlive_replanning(library: Path) -> None:
    entries = [
        (Declaration("direct", "a", "c"), Expert(library, "a", "c", 4)),
        (Declaration("first", "a", "b"), Expert(library, "a", "b")),
        (Declaration("second", "b", "d"), Expert(library, "b", "d")),
        (Declaration("cheaper", "b", "c"), Expert(library, "b", "c")),
    ]
    session = PlannedSession(entries, ["a", "b", "c", "d"])
    handle = session.planner.type_handle
    session.planner.run(array("q", [handle("a")] * 3),
                        array("q", [1, handle("c"), 3, 2, handle("d"), 3, 3, handle("a"), 1]))
    packed, missing = Packed(b"xy", array("q", [1, 2])), (-1., -1.)
    rows = [(0, "c", 4), (1, "d", 4), (2, "a", 0)]
    chains = [session.prepare(row, steps=2, input_type="a", output_type=target, capacity=1, budget=budget,
                              confidence=1.) for row, target, budget in rows]
    for chain, (row, target, budget) in zip(chains, rows, strict=True):
        expected = session.run(row, packed, input_type="a", output_type=target, capacity=1, budget=budget,
                               confidence=1., feedback=missing)
        actual = chain.run(packed, missing)
        assert actual[:3] == expected[:3] and list(actual.choices) == list(expected.choices)
        assert list(actual.lengths) == list(expected.lengths) and actual.storage == expected.storage
    # Replanning replaces the planner's witnesses, not the prepared ones.
    session.planner.run(array("q", [handle("a")]), array("q", [1, handle("b"), 1]))
    assert chains[1].run(packed, missing)[:3] == (4, 4, 2)
    chains[0].run(packed, (1., -1.))
    assert session.evidence(0) == (1, 1.)
    with pytest.raises(ValueError, match="does not fit"):
        session.prepare(0, steps=3, input_type="a", output_type="c", capacity=1, budget=4, confidence=1.,
                        workspace=Workspace(2, 1))

    # Prepared chains own their packed program and the buffers for dispatch.
    owner = ref(session._session)
    del session
    gc.collect()
    assert owner() is None
    assert chains[1].run(packed, missing)[:3] == (4, 4, 2)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_prepared_batches_in_one_call_match_successive_runs(library: Path) -> None:
    def prepared() -> tuple[PlannedSession, PreparedChain]:
        session = PlannedSession([(Declaration("direct", "a", "c"), Expert(library, "a", "c", 1))], ["a", "c"])
        handle = session.planner.type_handle
        session.planner.run(array("q", [handle("a")]), array("q", [1, handle("c"), 2]))
        return session, session.prepare(0, steps=2, input_type="a", output_type="c", capacity=1, budget=2,
                                        confidence=1.)

    feedback = [(1., -1.), (-1., 0.), (0., 1.)]
    payloads = [b"xy", b"zw", b"uv"]
    one, chain = prepared()
    expected = []
    for payload, rewards in zip(payloads, feedback, strict=True):
        result = chain.run(Packed(payload, array("q", [1, 2])), rewards)
        expected.append((result[:3], bytes(result.storage), list(result.lengths), list(result.choices)))
    other, batched = prepared()
    workspace = Workspace(6, 1)
    counters = batched.run_batches(Packed(b"".join(payloads), array("q", range(1, 7))), array("q", [2, 4, 6]),
                                   [reward for rewards in feedback for reward in rewards], workspace)
    for batch, (totals, storage, lengths, choices) in enumerate(expected):
        assert tuple(counters[3 * batch:3 * batch + 3]) == totals
        assert bytes(workspace._storage[2 * batch:2 * batch + 2]) == storage
        assert list(workspace._lengths[2 * batch:2 * batch + 2]) == lengths
        assert list(workspace._choices[2 * batch:2 * batch + 2]) == choices
    assert other.evidence(0) == one.evidence(0)
    with pytest.raises(ValueError, match="does not fit"):
        batched.run_batches(Packed(b"xy", array("q", [1, 2])), array("q", [2]), [-1., -1.], workspace)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_borrowed_batches_validate_before_evidence_and_reuse_counters(library: Path) -> None:
    session = PlannedSession([(Declaration("direct", "a", "c"), Expert(library, "a", "c", 1))], ["a", "c"])
    handle = session.planner.type_handle
    session.planner.run(array("q", [handle("a")]), array("q", [1, handle("c"), 2]))
    chain = session.prepare(0, steps=2, input_type="a", output_type="c", capacity=1, budget=2, confidence=1.)
    workspace = Workspace(4, 1)
    workspace._storage[:] = b"????"
    counters = array("q", [99]) * 6
    payload = memoryview(b"_abcd_")[1:-1]
    schedule = memoryview(array("q", [0, 2, 4]))[1:].toreadonly()
    feedback = array("d", [1.0]) * 4
    episodes = native.load("episodes")
    assert episodes is not None
    for offsets in ([1, 2, 3, 5], [1, 2, 3, -1], [1, 2, 3, 3], [1, 2, 2, 4]):
        with pytest.raises(episodes.EpisodeError):
            chain.run_batches(Packed(payload, array("q", offsets)), schedule, feedback, workspace,
                              counters=counters)
        assert session.evidence(0) == (0, 0.0)
        assert workspace._storage == b"????" and list(counters) == [99] * 6
    ends = array("q", [1, 2, 3, 4])
    packed = Packed(payload, memoryview(ends).toreadonly())
    with pytest.raises(episodes.EpisodeError):
        chain.run_batches(packed, array("q"), feedback, workspace)
    with pytest.raises(episodes.EpisodeError):
        chain.run_batches(packed, schedule, feedback, workspace, counters=array("q", [0]))
    with pytest.raises(ValueError, match="shares memory"):
        chain.run_batches(Packed(payload, memoryview(counters)[:4]), schedule, feedback, workspace,
                          counters=counters)
    assert session.evidence(0) == (0, 0.0)
    assert chain.run_batches(packed, schedule, feedback, workspace, counters=counters) is counters
    assert list(counters) == [2, 2, 2] * 2 and session.evidence(0) == (4, 4.0)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
@pytest.mark.parametrize("program", [[0, 0, 1, 1, 1], [0, 0, 1, 1, 1, -1], [0, 0, 1, 1, 1, 2, 0]])
def test_prepared_witness_rejects_a_program_shorter_than_its_givens(library: Path, program: list[int]) -> None:
    kernel = native.load("episodes")
    assert kernel is not None
    paths = native.library_path(library)
    with pytest.raises(kernel.EpisodeError):
        kernel.run_prepared_witness(array("q", program), 1., paths, array("q", [len(paths), 0, 0, 1]),
                                    array("q", [0]), array("d", [0.]), b"x", array("q", [1]), array("d", [-1.]),
                                    bytearray(1), array("q", [0]), array("q", [-1]), array("q", [0, 0, 0]))


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_witness_stream_carries_given_into_paid_invocation(library: Path) -> None:
    kernel = native.load("episodes")
    assert kernel is not None
    paths = native.library_path(library)
    columns = array("q", [len(paths), 0, 0, 1])
    episode = dict(input_type=0, output_type=0, capacity=1, budget=1, confidence=1.)
    state, carry = array("q", [0, 0]), bytearray(1)
    counts, rewards = array("q", [0]), array("d", [0.])
    given = array("q", [0])
    storage, lengths, choices = bytearray(1), array("q", [0]), array("q", [-1])

    def execute(row: list[int], message: bytes, feedback: float) -> tuple[int, int, int]:
        counters = array("q", [0, 0, 0])
        kernel.run_witness(state, carry, given, array("q", row), 1, paths, columns, counts, rewards,
                           episode, [message], b"", array("q"), [feedback], storage, lengths, choices, counters)
        spent, attempts, accepted = counters
        return spent, attempts, accepted

    assert execute([-1, 0, 1, 0], b"x", -1.) == (0, 0, 1)
    assert state.tolist() == [0, 1] and carry == b"x"
    assert execute([-1, 0, 1, 0, 0, 1, 0], b"y", 1.) == (1, 1, 1)
    assert state.tolist() == [1, 1] and carry == bytes([ord("x") ^ ord("y")])
    assert counts.tolist() == [1] and rewards.tolist() == [1.]
    assert execute([-1, 0, 1, 0, 0, 1, 0], b"z", 1.) == (0, 0, 0)
    assert state.tolist() == [1, 1] and counts.tolist() == [1]


@pytest.fixture(scope="module")
def port_library(tmp_path_factory: pytest.TempPathFactory) -> Path:
    directory = tmp_path_factory.mktemp("port-experts")
    target = directory / "ports.so"
    obj = compile_object("ports", directory)
    subprocess.run(["cc", "-dynamiclib" if sys.platform == "darwin" else "-shared",
                    obj, "-o", target], check=True, timeout=10)
    return target


def test_standalone_graph(sequence_source_library: Path) -> None:
    runtime = os.environ.get("ELISA_RUNTIME_OBJ")
    if not runtime:
        pytest.skip("set ELISA_RUNTIME_OBJ to link the standalone test")
    directory = sequence_source_library.parent
    obj = compile_object("graph", directory)
    program = directory / "graph"
    subprocess.run(["cc", obj, runtime, "-ldl", "-lm", "-o", program], check=True, timeout=10)
    subprocess.run([program], cwd=directory, check=True, timeout=5)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_graph_executes_join_in_declared_port_order(library: Path, port_library: Path,
                                                    monkeypatch: pytest.MonkeyPatch) -> None:
    entries = [
        (Declaration("left", "a", "m"), PortExpert(library, cost=2, abi=1)),
        (Declaration("right", "b", "n"), PortExpert(port_library)),
        (Declaration("join", ("m", "n"), "target"), PortExpert(port_library, cost=3)),
    ]
    session = GraphSession(entries, ["b", "a"], ["target"])
    planner = session.planner
    handle = planner.type_handle
    planner.run(array("q", [handle("b"), handle("a")]), array("q", [2, handle("target"), 3]))
    assert planner.result(0) is not None

    def reject(index: int) -> Never:
        raise AssertionError(f"decoded witness {index} in Python")

    monkeypatch.setattr(planner, "result", reject)
    payload = Packed(b"BAyg", array("q", [1, 2, 3, 4]))
    result = session.run(0, payload, steps=2, output_type="target", capacity=2,
                         intermediate_capacity=1, scratch=bytearray(4), budget=12, confidence=1.)
    assert (result.spent, result.attempts, result.accepted) == (12, 6, 2)
    assert list(result.choices) == [2, 2]
    assert [result.value(i) for i in range(2)] == [b"AC", b"gx"]
    with pytest.raises(RuntimeError) as small:
        session.run(0, payload, steps=2, output_type="target", capacity=2,
                    intermediate_capacity=1, scratch=bytearray(3), budget=12, confidence=1.)
    assert getattr(small.value, "code") == 7


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_graph_repeats_shared_occurrences_and_bounds_the_tape(port_library: Path) -> None:
    entries = [
        (Declaration("lift", "a", "m"), PortExpert(port_library)),
        (Declaration("join", ("m", "m"), "target"), PortExpert(port_library)),
    ]
    session = GraphSession(entries, ["a"], ["target"])
    planner = session.planner
    handle = planner.type_handle
    planner.run(array("q", [handle("a")]), array("q", [1, handle("target"), 3]))

    def execute(budget: int, tape_cells: int = 64) -> Result:
        return session.run(0, Packed(b"A", array("q", [1])), steps=1,
                           output_type="target", capacity=2, intermediate_capacity=1,
                           scratch=bytearray(3), budget=budget, confidence=1., tape_cells=tape_cells)

    blocked = execute(2)
    assert (blocked.spent, blocked.attempts, blocked.accepted) == (0, 0, 0)
    result = execute(3)
    assert (result.spent, result.attempts, result.accepted) == (3, 3, 1)
    assert result.value(0) == b"@@"
    with pytest.raises(RuntimeError) as limited:
        execute(3, tape_cells=4)
    assert getattr(limited.value, "code") == 7


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_graph_executes_nullary_plan_without_a_payload(port_library: Path) -> None:
    session = GraphSession([(Declaration("constant", (), "result"), PortExpert(port_library))],
                           [], ["result"])
    planner = session.planner
    planner.run(array("q"), array("q", [0, planner.type_handle("result"), 1]))
    result = session.run(0, Packed(b"", array("q")), steps=2, output_type="result",
                         capacity=1, scratch=bytearray(), budget=2, confidence=1.)
    assert (result.spent, result.attempts, result.accepted) == (2, 2, 2)
    assert [result.value(i) for i in range(2)] == [b"*", b"*"]


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_graph_executes_polymorphic_witness_without_decoding(
        library: Path, port_library: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    source, target = "box[pair[a,a]]", "marked[pair[a,a]]"
    session = GraphSession([
        (Declaration("project", "box[?value]", "?value"), PortExpert(library, cost=2, abi=1)),
        (Declaration("mark", "?value", "marked[?value]"), PortExpert(port_library)),
    ], [source], [target])
    planner = session.planner
    planner.run(array("q", [planner.type_handle(source)]),
                array("q", [1, planner.type_handle(target), 3]))
    assert planner.result(0) is not None

    def reject(index: int) -> Never:
        raise AssertionError(f"decoded witness {index} in Python")

    monkeypatch.setattr(planner, "result", reject)
    observation = Packed(b"AC", array("q", [1, 2]))
    ready = session.prepare(0, steps=2, output_type=target, capacity=1, budget=6,
                            confidence=1., scratch=bytearray(2))
    direct = session.run(0, observation, steps=2, output_type=target, capacity=1,
                         budget=6, confidence=1., scratch=bytearray(2))
    planner.run(array("q"), array("q", [0, planner.type_handle(target), 1]))
    for result in direct, ready.run(observation):
        assert (result.spent, result.attempts, result.accepted) == (6, 4, 2)
        assert [result.value(i) for i in range(2)] == [b"@", b"B"]


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
@pytest.mark.parametrize("binding, child, target", [
    ([1, 2], 0, [1, 0]),     # Wrong input type after substitution.
    ([1, -1], 0, [1, 0]),    # Non-ground binding.
    ([1, 1], 0, [1, 0]),     # Incomplete constructor.
    ([2, 0, 0], 0, [1, 0]),  # Two terms in a binding.
    ([1, 0], 1, [1, 0]),     # Self-edge.
    ([1, 0], 0, [1, 2]),     # Wrong result type.
])
def test_graph_rejects_forged_polymorphic_types(binding: list[int], child: int, target: list[int]) -> None:
    kernel = native.load("episodes")
    assert kernel is not None
    contracts = dict(arities=[0, 1, 0], patterns=[1, -1, -1], ends=[3], costs=[1])
    givens = [dict(handle=0, tokens=[0])]
    episode = dict(target=1, capacity=1, intermediate_capacity=1, budget=3,
                   confidence=1., tape_cells=64)
    witness = array("q", [-1, 0, 1, 0, 0, 1, *binding, child])
    with pytest.raises(kernel.EpisodeError) as rejected:
        kernel.prepare_typed_graph(contracts, givens, episode, array("q", target), witness)
    assert rejected.value.code == 1


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
@pytest.mark.parametrize("witness", [
    [-1, 0, 1, 0, -1, 0, 1, 1, 0, 2, 1, 0],
    [-1, 0, 1, 0, -1, 0, 1, 1, 0, 2, 0, 0],
    [-1, 0, 1, 0, -1, 0, 1, 1, 0, 2, 0, 2],
    [-1, 0, 1, 0, -1, 0, 1, 1],
])
def test_graph_rejects_forged_dependency_before_opening_library(witness: list[int]) -> None:
    kernel = native.load("episodes")
    assert kernel is not None
    expert = dict(library="/not-present/native-ports.so", inputs=[0, 1], output=2, abi=2, cost=1)
    givens = [dict(handle=0, tokens=[0]), dict(handle=1, tokens=[1])]
    episode = dict(target=2, capacity=1, intermediate_capacity=1, budget=5,
                   confidence=1., tape_cells=64)
    with pytest.raises(kernel.EpisodeError) as rejected:
        kernel.run_graph([expert], givens, episode, array("q", witness), b"ab",
                         array("q", [1, 2]), bytearray(2), bytearray(1),
                         array("q", [0]), array("q", [-1]))
    assert rejected.value.code == 1


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_prepared_graph_reuses_tape_and_checks_changing_batches(port_library: Path) -> None:
    entries = [
        (Declaration("left", "a", "m"), PortExpert(port_library, cost=2)),
        (Declaration("right", "b", "n"), PortExpert(port_library)),
        (Declaration("join", ("m", "n"), "target"), PortExpert(port_library, cost=3)),
    ]
    session = GraphSession(entries, ["b", "a"], ["target"])
    planner = session.planner
    handle = planner.type_handle
    givens = array("q", [handle("b"), handle("a")])
    planner.run(givens, array("q", [2, handle("target"), 3]))
    prepared = session.prepare(0, steps=2, output_type="target", capacity=2, budget=12,
                               confidence=1., intermediate_capacity=1, scratch=bytearray(4))
    with pytest.raises(RuntimeError, match="before inspecting"):
        prepared.result()
    ends = array("q", [1, 2, 3, 4])
    payload = Packed(bytearray(b"BAyg"), ends)
    for data in (b"BAyg", b"ABqp"):
        assert isinstance(payload.data, bytearray)
        payload.data[:] = data
        expected = session.run(0, payload, steps=2, output_type="target", capacity=2,
                               intermediate_capacity=1, scratch=bytearray(4), budget=12, confidence=1.)
        actual = prepared.run(payload)
        assert actual == expected
    planner.run(givens, array("q", [2, handle("target"), 1]))
    assert planner.result(0) is None
    assert prepared.run(payload) == actual
    ends[1] = 0
    with pytest.raises(RuntimeError):
        prepared.execute(payload)
    with pytest.raises(RuntimeError, match="before inspecting"):
        prepared.result()
    ends[1] = 2
    assert prepared.run(payload).accepted == 2


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_batches_sharing_memory_with_outputs_or_scratch_are_refused(port_library: Path) -> None:
    entries = [
        (Declaration("left", "a", "m"), PortExpert(port_library, cost=2)),
        (Declaration("right", "b", "n"), PortExpert(port_library)),
        (Declaration("join", ("m", "n"), "target"), PortExpert(port_library, cost=3)),
    ]
    session = GraphSession(entries, ["b", "a"], ["target"])
    handle = session.planner.type_handle
    session.planner.run(array("q", [handle("b"), handle("a")]), array("q", [2, handle("target"), 3]))
    scratch = bytearray(4)
    prepared = session.prepare(0, steps=2, output_type="target", capacity=2, budget=12,
                               confidence=1., intermediate_capacity=1, scratch=scratch)
    ends = array("q", [1, 2, 3, 4])
    payload = Packed(bytearray(b"BAyg"), ends)
    result = prepared.run(payload)
    expected = bytes(result.storage)
    # The same buffer, a view of part of it, and the scratch are all caught where Elisa is called.
    for shared in (result.storage, memoryview(result.storage)[0:4], memoryview(scratch)):
        with pytest.raises(ValueError, match="shares memory"):
            prepared.run(Packed(shared, ends))
    assert bytes(prepared.run(payload).storage) == expected
    result.storage.append(0)  # Refused calls released the buffers they borrowed.
    result.storage.pop()


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
@pytest.mark.parametrize(("program", "columns", "paths"), [
    ([1, 2, 1, 1, -1, 0], [3, 1, 1, 2], b"bad"),
    ([1, 2, 1, 1, -1, 0], [4, 2, 1, 2], b"bad\0"),
    ([1, 2, 1, 1, -1, 0], [4, 1, 0, 2], b"bad\0"),
    ([1, 2, 1, 1, -1, -1], [4, 1, 1, 2], b"bad\0"),
    ([1, 2, 1, 1, -2, 0], [4, 1, 1, 2], b"bad\0"),
])
def test_prepared_graph_checks_raw_descriptor_before_dispatch(program: list[int], columns: list[int],
                                                              paths: bytes) -> None:
    kernel = native.load("episodes")
    assert kernel is not None
    counters = array("q", [99, 99, 99])
    with pytest.raises(kernel.EpisodeError) as rejected:
        kernel.run_prepared_graph(array("q", program), paths, array("q", columns),
                                  1., b"a", array("q", [1]), bytearray(1), bytearray(1),
                                  array("q", [0]), array("q", [-1]), counters)
    assert rejected.value.code == 1
    assert counters.tolist() == [99, 99, 99]


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_prepared_graph_empty_batch_needs_no_row_storage() -> None:
    kernel = native.load("episodes")
    assert kernel is not None
    capacity = 2**63 - 1
    counters = array("q", [99, 99, 99])
    kernel.run_prepared_graph(array("q", [capacity, 1, capacity, capacity, -1]),
                              b"", array("q"), 1., b"", array("q"), bytearray(), bytearray(),
                              array("q"), array("q"), counters)
    assert counters.tolist() == [0, 0, 0]


def framed_sequence(*items: bytes) -> bytes:
    return len(items).to_bytes(8, "little") + b"".join(
        len(item).to_bytes(8, "little") + item for item in items)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_graph_executes_each_occurrence_of_map_argument(port_library: Path) -> None:
    source, target = "seq[a]", "joined"
    session = GraphSession([
        (Declaration("mark", "a", "b"), PortExpert(port_library, cost=2)),
        (Declaration("join", ("seq[b]", "seq[b]"), target), PortExpert(port_library, cost=2)),
    ], [source], [target])
    planner = session.planner
    planner.run(array("q", [planner.type_handle(source)]),
                array("q", [1, planner.type_handle(target), 4]))
    payload = framed_sequence(b"A", b"C")
    packed = Packed(payload, array("q", [len(payload)]))

    def prepare(budget: int, scratch: int = 78) -> PreparedGraph:
        return session.prepare_graph_maps(
            0, steps=1, output_type=target, capacity=2, budget=budget,
            confidence=1., scratch=bytearray(scratch), map_scratch=bytearray(1),
            map_capacity=26, source_capacity=26, leaf_capacity=1)

    result = prepare(10).run(packed)
    assert (result.spent, result.attempts, result.value(0)) == (10, 5, b"\x02\x02")
    partial = prepare(9).run(packed)
    assert (partial.spent, partial.attempts, partial.value(0)) == (4, 2, None)
    blocked = prepare(1).run(packed)
    assert (blocked.spent, blocked.attempts, blocked.value(0)) == (0, 0, None)
    with pytest.raises(RuntimeError) as small:
        prepare(10, scratch=77).run(packed)
    assert getattr(small.value, "code") == 7


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_sequence_map_runs_ground_body_in_independent_scopes(library: Path, port_library: Path) -> None:
    entries = [
        (Declaration("transform", "a", "middle"), PortExpert(port_library)),
        (Declaration("finish", "middle", "b"), PortExpert(library, abi=1)),
    ]
    session = GraphSession(entries, ["seq[a]"], ["seq[b]"])
    planner = session.planner
    planner.run(array("q", [planner.type_handle("seq[a]")]),
                array("q", [1, planner.type_handle("seq[b]"), 4]))
    prepared = session.prepare_sequence_map(0, input_element="a", output_element="b",
                                            element_capacity=1, budget=4, confidence=1.,
                                            scratch=bytearray(2), storage=bytearray(26))
    payload = framed_sequence(b"a", b"z")
    result = prepared.run(payload)
    assert (result.spent, result.attempts) == (4, 4)
    # The ABI v1 fixture uses the previous answer if one is provided.
    # Independent map elements must never see a sibling's answer.
    assert result.value() == framed_sequence(b"`", b"{")
    empty = prepared.run(framed_sequence())
    assert (empty.spent, empty.attempts) == (0, 0)
    assert empty.value() == framed_sequence()

    for malformed in (b"", payload[:-1], payload + b"extra", framed_sequence(b"", b"x"),
                      b"\xff" * 8):
        with pytest.raises(RuntimeError) as rejected:
            prepared.run(malformed)
        assert getattr(rejected.value, "code") == 2

    limited = session.prepare_sequence_map(0, input_element="a", output_element="b",
                                           element_capacity=1, budget=3, confidence=1.,
                                           scratch=bytearray(2), storage=bytearray(26))
    blocked = limited.run(payload)
    assert (blocked.spent, blocked.attempts, blocked.value()) == (0, 0, None)
    with pytest.raises(RuntimeError) as wrong_target:
        session.prepare_sequence_map(0, input_element="a", output_element="middle",
                                     element_capacity=1, budget=4, confidence=1.,
                                     scratch=bytearray(2), storage=bytearray(26))
    assert getattr(wrong_target.value, "code") == 1


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_sequence_map_checks_resource_bounds_before_loading() -> None:
    kernel = native.load("episodes")
    assert kernel is not None
    # The ordinary singleton body is one unary expert. The library need
    # not exist to reject unaffordable or undersized requests.
    path = b"/not-present/native-ports.so\0"
    columns = array("q", [len(path), 1, 1, 2])
    program = array("q", [1, 2, 1, 1, -1, 0])
    payload = framed_sequence(b"x", b"y")
    counters = array("q", [99, 99, 99])
    with pytest.raises(RuntimeError) as small:
        kernel.run_sequence_map(program, path, columns, 1., payload, bytearray(1), bytearray(25), counters)
    assert getattr(small.value, "code") == 7
    assert counters.tolist() == [99, 99, 99]
    program[1] = 1
    kernel.run_sequence_map(program, path, columns, 1., payload, bytearray(1), bytearray(26), counters)
    assert counters.tolist() == [0, 0, 0]


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_sequence_map_lifts_a_join_with_repeated_children(port_library: Path) -> None:
    expert = PortExpert(port_library)
    session = GraphSession([
        (Declaration("lift", "a", "middle"), expert),
        (Declaration("pair", ("middle", "middle"), "b"), expert),
    ], ["seq[a]"], ["seq[b]"])
    planner = session.planner
    planner.run(array("q", [planner.type_handle("seq[a]")]),
                array("q", [1, planner.type_handle("seq[b]"), 4]))
    prepared = session.prepare_sequence_map(
        0, input_element="a", output_element="b", element_capacity=2, intermediate_capacity=1,
        budget=6, confidence=1., scratch=bytearray(3), storage=bytearray(28))
    result = prepared.run(framed_sequence(b"A", b"C"))
    assert (result.spent, result.attempts, result.written) == (6, 6, 28)
    assert result.value() == framed_sequence(b"@@", b"BB")


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_nested_map_reserves_every_leaf_and_preserves_empty_branches(port_library: Path) -> None:
    source, target = "seq[seq[a]]", "seq[seq[b]]"
    session = GraphSession([
        (Declaration("transform", "a", "b"), PortExpert(port_library, cost=2)),
    ], [source], [target])
    planner = session.planner
    planner.run(array("q", [planner.type_handle(source)]),
                array("q", [1, planner.type_handle(target), 4]))
    payload = framed_sequence(framed_sequence(b"A", b"CC"), framed_sequence(), framed_sequence(b"D"))
    expected = framed_sequence(framed_sequence(b"@", b"B"), framed_sequence(), framed_sequence(b"E"))

    def prepare(budget: int, capacity: int = len(expected)) -> PreparedSequenceMap:
        return session.prepare_nested_map(0, output_type=target, leaf_capacity=1,
                                          budget=budget, confidence=1., scratch=bytearray(2),
                                          storage=bytearray(capacity))

    prepared = prepare(6)
    result = prepared.run(payload)
    assert (result.spent, result.attempts, result.value()) == (6, 3, expected)
    blocked = prepare(5).run(payload)
    assert (blocked.spent, blocked.attempts, blocked.value()) == (0, 0, None)
    empty = framed_sequence(framed_sequence(), framed_sequence())
    empty_result = prepared.run(empty)
    assert (empty_result.spent, empty_result.attempts, empty_result.value()) == (0, 0, empty)
    for malformed in (payload[:-1], payload + b"!", framed_sequence(b"x"),
                      framed_sequence(framed_sequence(b"X") + b"x")):
        with pytest.raises(RuntimeError) as invalid:
            prepared.run(malformed)
        assert getattr(invalid.value, "code") == 2
    with pytest.raises(RuntimeError) as undersized:
        prepare(6, len(expected) - 1).run(payload)
    assert getattr(undersized.value, "code") == 7


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_nested_polymorphic_map_exceeds_two_levels(port_library: Path) -> None:
    source, target = "a", "box[a]"
    for _ in range(4):
        source, target = f"seq[{source}]", f"seq[{target}]"
    session = GraphSession([
        (Declaration("transform", "?item", "box[?item]"), PortExpert(port_library)),
    ], [source], [target])
    planner = session.planner
    planner.run(array("q", [planner.type_handle(source)]),
                array("q", [1, planner.type_handle(target), 6]))
    payload, expected = b"A", b"@"
    for _ in range(4):
        payload, expected = framed_sequence(payload), framed_sequence(expected)
    prepared = session.prepare_nested_map(0, output_type=target, leaf_capacity=1, budget=1,
                                          confidence=1., scratch=bytearray(1),
                                          storage=bytearray(len(expected)))
    result = prepared.run(payload)
    assert (result.spent, result.attempts, result.value()) == (1, 1, expected)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_nested_map_checks_entire_input_before_opening_library() -> None:
    kernel = native.load("episodes")
    assert kernel is not None
    path = b"/not-present/native-ports.so\0"
    columns = array("q", [len(path), 1, 1, 2])
    program = array("q", [2, 1, 2, 1, 1, -1, 0])
    valid_prefix = framed_sequence(b"A")
    counters = array("q", [99, 99, 99])
    malformed = framed_sequence(valid_prefix, framed_sequence(b"C") + b"!")
    with pytest.raises(kernel.EpisodeError) as invalid:
        kernel.run_nested_map(program, path, columns, 1., malformed, bytearray(1),
                              bytearray(len(malformed)), counters)
    assert invalid.value.code == 2
    assert counters.tolist() == [99, 99, 99]


@pytest.fixture(scope="module")
def sequence_source_library(port_library: Path) -> Path:
    directory = port_library.parent
    target = directory / "sequence_source.so"
    obj = compile_object("sequence_source", directory)
    subprocess.run(["cc", "-dynamiclib" if sys.platform == "darwin" else "-shared",
                    obj, "-o", target], check=True, timeout=10)
    return target


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_graph_consumes_a_computed_polymorphic_map_below_an_application(
        sequence_source_library: Path, port_library: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    inputs, target = ("box[a]", "side"), "done"
    session = GraphSession([
        (Declaration("collect", "box[?item]", "seq[?item]"), PortExpert(sequence_source_library, cost=3)),
        (Declaration("mark", "?item", "tag[?item]"), PortExpert(port_library)),
        (Declaration("summarize", "seq[tag[a]]", "summary"), PortExpert(port_library, cost=2)),
        (Declaration("join", ("summary", "side"), target), PortExpert(port_library, cost=4)),
    ], inputs, [target])
    planner = session.planner
    planner.run(array("q", [planner.type_handle(kind) for kind in inputs]),
                array("q", [2, planner.type_handle(target), 5]))
    assert planner.result(0) is not None

    def reject(index: int) -> Never:
        raise AssertionError(f"decoded composed witness {index} in Python")

    monkeypatch.setattr(planner, "result", reject)
    prepared = session.prepare_graph_maps(
        0, steps=2, output_type=target, capacity=2, budget=21, confidence=1.,
        scratch=bytearray(30), map_scratch=bytearray(3), intermediate_capacity=1,
        map_capacity=26, source_capacity=26, leaf_capacity=1)
    planner.run(array("q"), array("q", [0, planner.type_handle(target), 1]))
    result = prepared.run(Packed(b"ACZXY", array("q", [2, 3, 4, 5])))
    assert (result.spent, result.attempts, result.accepted) == (21, 9, 2)
    assert list(result.choices) == [3, 3]
    assert [result.value(i) for i in range(2)] == [b"\x03Z", b"\x00Y"]


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_computed_inner_maps_share_budget_in_outer_order(
        sequence_source_library: Path, port_library: Path) -> None:
    given, target = "seq[box[a]]", "seq[seq[marked[a]]]"
    session = GraphSession([
        (Declaration("collect", "box[?item]", "seq[?item]"), PortExpert(sequence_source_library, cost=3)),
        (Declaration("mark", "?item", "marked[?item]"), PortExpert(port_library, cost=2)),
    ], [given], [target])
    planner = session.planner
    planner.run(array("q", [planner.type_handle(given)]),
                array("q", [1, planner.type_handle(target), 4]))
    assert planner.result(0) is not None
    payload = framed_sequence(b"A", b"CD")
    expected = framed_sequence(framed_sequence(b"@"), framed_sequence(b"B", b"E"))

    def prepare(budget: int) -> PreparedSequenceMap:
        return session.prepare_inner_computed_map(
            0, input_element="a", output_element="marked[a]", element_capacity=1, source_capacity=26,
            inner_capacity=26, budget=budget, confidence=1., scratch=bytearray(3), storage=bytearray(76))

    prepared = prepare(12)
    result = prepared.run(payload)
    assert (result.spent, result.attempts, result.value()) == (12, 5, expected)
    for budget, spent, attempts in ((11, 8, 3), (7, 5, 2), (3, 3, 1), (2, 0, 0)):
        result = prepare(budget).run(payload)
        assert (result.spent, result.attempts, result.value()) == (spent, attempts, None)
    # The first source scores below threshold, but the next element still runs.
    rejected = prepared.run(framed_sequence(b"\xff", b"C"))
    assert (rejected.spent, rejected.attempts, rejected.value()) == (8, 3, None)
    with pytest.raises(RuntimeError) as failed:
        prepared.run(framed_sequence(b"A", b"BCD"))
    assert getattr(failed.value, "code") == 4
    assert prepared.run(payload).value() == expected
    empty = prepared.run(framed_sequence())
    assert (empty.spent, empty.attempts, empty.value()) == (0, 0, framed_sequence())


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_computed_inner_maps_check_outer_frame_before_dispatch() -> None:
    kernel = native.load("episodes")
    assert kernel is not None
    path = b"/not-present/sequence-source.so\0"
    columns = array("q", [len(path), 1, 1, 2])
    # Two valid unary tapes and room for one source frame per outer item.
    program = array("q", [17, 6, 1, 4, 17, 1, -1, 0, 1, 4, 1, 1, -1, 0])
    counters = array("q", [99, 99, 99])
    with pytest.raises(kernel.EpisodeError) as malformed:
        kernel.run_inner_computed_map(program, path, columns, 1., framed_sequence(b"A") + b"x",
                                      bytearray(1), bytearray(58), counters)
    assert malformed.value.code == 2
    assert counters.tolist() == [99, 99, 99]


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_computed_inner_map_can_have_supplied_maps_below_it(
        sequence_source_library: Path, port_library: Path) -> None:
    kernel = native.load("episodes")
    assert kernel is not None
    # Type tokens represent the outer item, inner leaf, result leaf and sequence.
    contracts = dict(arities=[0, 0, 0, 1], patterns=[3, 3, 1, 0, 0, 2, 1],
                     ends=[5, 7], costs=[1, 1])
    element = dict(handle=0, tokens=[3, 1])
    sequence = dict(handle=0, tokens=[3, 3, 1])
    episode = dict(target=0, capacity=1, intermediate_capacity=1, budget=3,
                   confidence=1., tape_cells=32)
    # Each inner source uses its outer item twice, yielding two sub-branches.
    witness = array("q", [-1, 0, 1, 0, 0, 2, 0, 0, -1, 0, 1, 1, 1, 1, 2,
                          -1, 0, 2, 3, 1, -2, 2, 1, 1, 3, 4, -2, 2, 2, 3, 1, 5, 1,
                          -1, 0, 2, 3, 0, -2, 2, 1, 0, 6, 7])
    inner = framed_sequence(framed_sequence(b"@"), framed_sequence(b"@"))
    prepared = kernel.prepare_inner_computed_map(
        contracts, array("q", [3, 0]), element, sequence, len(inner), len(inner),
        episode, array("q", [3, 2]), witness, True)
    source_path = os.fsencode(sequence_source_library) + b"\0"
    paths = source_path + os.fsencode(port_library) + b"\0"
    calls = array("q", [len(source_path), 2, 1, 2, len(paths), 1, 1, 2])
    expected = framed_sequence(inner)
    output = bytearray(len(expected))
    counters = array("q", [0, 0, 0])
    kernel.run_inner_computed_map(array("q", prepared), paths, calls, 1.,
                                  framed_sequence(b"A"), bytearray(1), output, counters)
    assert counters.tolist() == [3, 3, len(expected)]
    assert output == expected


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_nested_computed_map_reserves_leaves_after_source(
        sequence_source_library: Path, port_library: Path) -> None:
    source_types = ["box[a]", "other[a]"]
    target = "seq[seq[marked[a]]]"
    session = GraphSession([
        (Declaration("collect", ("box[?item]", "other[?item]"), "seq[seq[?item]]"),
         PortExpert(sequence_source_library, cost=3)),
        (Declaration("mark", "?item", "marked[?item]"), PortExpert(port_library, cost=2)),
    ], source_types, [target])
    planner = session.planner
    planner.run(array("q", [planner.type_handle(kind) for kind in source_types]),
                array("q", [2, planner.type_handle(target), 4]))
    assert planner.result(0) is not None
    source = Packed(b"ACC", array("q", [1, 3]))
    expected = framed_sequence(framed_sequence(b"@"), framed_sequence(b"B", b"B"))

    def prepare(budget: int) -> PreparedComputedMap:
        return session.prepare_computed_map(
            0, input_element="seq[a]", output_element="seq[marked[a]]", element_capacity=1,
            budget=budget, confidence=1., scratch=bytearray(3), sequence=bytearray(len(expected)),
            storage=bytearray(len(expected)), nested=True)

    result = prepare(9).run(source)
    assert (result.spent, result.attempts, result.value()) == (9, 4, expected)
    body_skipped = prepare(8).run(source)
    assert (body_skipped.spent, body_skipped.attempts, body_skipped.value()) == (3, 1, None)
    source_skipped = prepare(2).run(source)
    assert (source_skipped.spent, source_skipped.attempts, source_skipped.value()) == (0, 0, None)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_nested_computed_map_rejects_source_frame_before_opening_body(port_library: Path) -> None:
    source_types = ["left", "right"]
    target = "seq[seq[b]]"
    session = GraphSession([
        (Declaration("collect", tuple(source_types), "seq[seq[a]]"), PortExpert(port_library)),
        (Declaration("mark", "a", "b"), PortExpert(port_library.with_suffix(".missing"))),
    ], source_types, [target])
    planner = session.planner
    planner.run(array("q", [planner.type_handle(kind) for kind in source_types]),
                array("q", [2, planner.type_handle(target), 4]))
    prepared = session.prepare_computed_map(
        0, input_element="seq[a]", output_element="seq[b]", element_capacity=1,
        budget=3, confidence=1., scratch=bytearray(2), sequence=bytearray(58),
        storage=bytearray(58), nested=True)
    # The source returns two opaque bytes. The malformed frame must be
    # reported before attempting to resolve the missing body library.
    with pytest.raises(RuntimeError) as malformed:
        prepared.run(Packed(b"AC", array("q", [1, 2])))
    assert getattr(malformed.value, "code") == 2


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
@pytest.mark.parametrize("computed", [False, True])
def test_polymorphic_map_preserves_nested_bindings(
        sequence_source_library: Path, port_library: Path, computed: bool,
        monkeypatch: pytest.MonkeyPatch) -> None:
    element, output = "pair[a,a]", "marked[pair[a,a]]"
    given = f"box[{element}]" if computed else f"seq[{element}]"
    goal = f"seq[{output}]"
    session = GraphSession([
        (Declaration("collect", "box[?item]", "seq[?item]"), PortExpert(sequence_source_library, cost=3)),
        (Declaration("mark", "?item", "marked[?item]"), PortExpert(port_library, cost=2)),
    ], [given], [goal])
    planner = session.planner
    planner.run(array("q", [planner.type_handle(given)]),
                array("q", [1, planner.type_handle(goal), 3]))
    assert planner.result(0) is not None

    def reject(index: int) -> Never:
        raise AssertionError(f"decoded map witness {index} in Python")

    monkeypatch.setattr(planner, "result", reject)
    if computed:
        program = session.prepare_computed_map(
            0, input_element=element, output_element=output, element_capacity=1, budget=7,
            confidence=1., scratch=bytearray(2), sequence=bytearray(26), storage=bytearray(26))
        result = program.run(Packed(b"AC", array("q", [2])))
        assert (result.spent, result.attempts) == (7, 3)
    else:
        mapped = session.prepare_sequence_map(
            0, input_element=element, output_element=output, element_capacity=1, budget=4,
            confidence=1., scratch=bytearray(1), storage=bytearray(26))
        result = mapped.run(framed_sequence(b"A", b"C"))
        assert (result.spent, result.attempts) == (4, 2)
    assert result.value() == framed_sequence(b"@", b"B")


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
@pytest.mark.parametrize("binding", [[2], [1, 2], [2, 0, 0]])
def test_polymorphic_map_rejects_forged_binding(binding: list[int]) -> None:
    kernel = native.load("episodes")
    assert kernel is not None
    contracts = dict(arities=[0, 1, 0, 1], patterns=[1, -1, -1], ends=[3], costs=[1])
    element = dict(handle=0, tokens=[0])
    episode = dict(target=0, capacity=1, intermediate_capacity=1, budget=2,
                   confidence=1., tape_cells=32)
    # The body applies box[?item] to the element, then the map lifts it.
    witness = array("q", [-1, 0, 1, 0, 0, 1, *binding, 0,
                          -1, 0, 2, 3, 0, -2, 2, 1, 0, 1, 2])
    with pytest.raises(kernel.EpisodeError) as rejected:
        kernel.prepare_typed_sequence_map(contracts, element, array("q", [3, 0]),
                                          episode, array("q", [1, 0]), witness)
    assert rejected.value.code == 1


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_computed_map_charges_source_before_reserving_body_budget(
        sequence_source_library: Path, port_library: Path,
        monkeypatch: pytest.MonkeyPatch) -> None:
    entries = [
        (Declaration("source", "bytes", "seq[a]"), PortExpert(sequence_source_library, cost=3)),
        (Declaration("transform", "a", "b"), PortExpert(port_library, cost=2)),
    ]
    session = GraphSession(entries, ["bytes"], ["seq[b]"])
    planner = session.planner
    handle = planner.type_handle
    planner.run(array("q", [handle("bytes")]), array("q", [1, handle("seq[b]"), 3]))
    assert planner.result(0) is not None

    def reject(index: int) -> Never:
        raise AssertionError(f"decoded computed map {index} in Python")

    monkeypatch.setattr(planner, "result", reject)
    observation = Packed(b"AC", array("q", [2]))

    def prepare(budget: int) -> PreparedComputedMap:
        return session.prepare_computed_map(0, input_element="a", output_element="b",
                                            element_capacity=1, budget=budget, confidence=1.,
                                            scratch=bytearray(2), sequence=bytearray(26),
                                            storage=bytearray(26))

    ready = prepare(7)
    result = ready.run(observation)
    assert (result.spent, result.attempts, result.written) == (7, 3, 26)
    assert result.value() == framed_sequence(b"@", b"B")
    assert ready.run(Packed(b"z", array("q", [1]))).value() == framed_sequence(b"{")
    skipped_body = prepare(6).run(observation)
    assert (skipped_body.spent, skipped_body.attempts, skipped_body.written) == (3, 1, 0)
    skipped_source = prepare(2).run(observation)
    assert (skipped_source.spent, skipped_source.attempts, skipped_source.written) == (0, 0, 0)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_computed_map_empty_sequence_spends_only_source_price(
        sequence_source_library: Path, port_library: Path) -> None:
    entries = [
        (Declaration("source", (), "seq[a]"), PortExpert(sequence_source_library, cost=1)),
        (Declaration("transform", "a", "b"), PortExpert(port_library, cost=2)),
    ]
    session = GraphSession(entries, [], ["seq[b]"])
    planner = session.planner
    planner.run(array("q"), array("q", [0, planner.type_handle("seq[b]"), 3]))
    prepared = session.prepare_computed_map(
        0, input_element="a", output_element="b", element_capacity=1, budget=1,
        confidence=1., scratch=bytearray(), sequence=bytearray(8), storage=bytearray(8))
    result = prepared.run(Packed(b"", array("q")))
    assert (result.spent, result.attempts, result.written) == (1, 1, 8)
    assert result.value() == framed_sequence()


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_computed_map_confidence_is_local_to_each_execution(
        sequence_source_library: Path) -> None:
    session = GraphSession([
        (Declaration("source", "bytes", "seq[a]"), PortExpert(sequence_source_library, cost=3)),
        (Declaration("box", "a", "b"), PortExpert(sequence_source_library, cost=2)),
    ], ["bytes"], ["seq[b]"])
    planner = session.planner
    planner.run(array("q", [planner.type_handle("bytes")]),
                array("q", [1, planner.type_handle("seq[b]"), 3]))
    prepared = session.prepare_computed_map(
        0, input_element="a", output_element="b", element_capacity=17, budget=7,
        confidence=0.7, scratch=bytearray(2), sequence=bytearray(26), storage=bytearray(58))

    # The source and both body executions each score 0.75.
    accepted = prepared.run(Packed(b"\xfe\xfe", array("q", [2])))
    assert (accepted.spent, accepted.attempts) == (7, 3)
    item = framed_sequence(b"\xfe")
    assert accepted.value() == framed_sequence(item, item)

    rejected_source = prepared.run(Packed(b"\xffA", array("q", [2])))
    assert (rejected_source.spent, rejected_source.attempts, rejected_source.value()) == (3, 1, None)

    rejected_body = prepared.run(Packed(b"A\xff", array("q", [2])))
    assert (rejected_body.spent, rejected_body.attempts, rejected_body.value()) == (7, 3, None)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_computed_map_validates_body_tape_before_opening_source() -> None:
    kernel = native.load("episodes")
    assert kernel is not None
    path = b"/not-present/native-sequence-source.so\0"
    columns = array("q", [len(path), 1, 1, 2])
    # One valid source invocation and a body with an out-of-range opcode.
    program = array("q", [6, 1, 2, 26, 1, -1, 0, 1, 2, 1, 1, -1, 1])
    counters = array("q", [99, 99, 99])
    with pytest.raises(kernel.EpisodeError) as rejected:
        kernel.run_computed_map(program, path, columns, 1., b"a", array("q", [1]),
                                bytearray(1), bytearray(26), bytearray(26), counters)
    assert rejected.value.code == 1
    assert counters.tolist() == [99, 99, 99]


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
@pytest.mark.parametrize("hops", [2, 3, 4, 17])
def test_minimum_route_working_memory_and_budget(library: Path, hops: int) -> None:
    goal = str(hops)
    chain = [Expert(library, str(i), str(i + 1)) for i in range(hops)]
    # Neither the more expensive direct call nor the cycle may be loaded.
    missing = library.with_suffix(".missing")
    session = Session([Expert(missing, "0", goal, hops + 1), *chain, Expert(missing, "1", "0")])
    planned = session.plan("0", goal, budget=3 * hops - 1)
    assert planned is not None and planned.cost == hops
    assert planned.indices == tuple(range(1, hops + 1))
    assert session.plan("0", goal, budget=hops - 1) is None
    result = session.run([b"a", b"b", b"c"], input_type="0", output_type=goal,
                         budget=3 * hops - 1, confidence=1., capacity=1, feedback=[-1.] * 3,
                         minimum_cost=True)
    assert (result.spent, result.attempts, result.accepted) == (2 * hops, 2 * hops, 2)
    assert list(result.choices) == [hops, hops, -1]
    assert [result.value(i) for i in range(3)] == [b"a", b"\x03", None]
    assert all(session.evidence(i) == (0, 0.) for i in planned.indices)
    with pytest.raises(RuntimeError):
        session.run([b"a"], input_type="0", output_type=goal, budget=hops, confidence=0.,
                    capacity=1, feedback=[1.], minimum_cost=True)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_minimum_route_stops_at_rejected_intermediate(library: Path) -> None:
    session = Session([Expert(library, "a", "b"), Expert(library.with_suffix(".missing"), "b", "c")])
    session.run([b"x"], input_type="a", output_type="b", capacity=1,
                budget=1, confidence=1., feedback=[0.])
    result = session.run([b"y", b"z"], input_type="a", output_type="c", capacity=1,
                         budget=2, confidence=0.75, feedback=[-1., -1.], minimum_cost=True)
    assert result.spent == result.attempts == 1 and result.accepted == 0
    assert list(result.choices) == [0, -1]
    assert result.value(0) is None and session.evidence(0) == (1, 0.)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_minimum_route_avoids_overflow_and_missing_paths(library: Path) -> None:
    limit = 2**63 - 1
    session = Session([Expert(library, "a", "b", limit), Expert(library, "b", "c")])
    assert session.plan("a", "c", budget=limit) is None
    direct = session.plan("a", "b", budget=limit)
    assert direct is not None and direct.cost == limit
    result = session.run([b"x"], input_type="a", output_type="c", capacity=1, budget=limit,
                         confidence=1., feedback=[-1.], minimum_cost=True)
    assert result.spent == result.attempts == result.accepted == 0
    assert result.value(0) is None and result.choices[0] == -1


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_native_routes_match_all_three_type_graphs(tmp_path: Path) -> None:
    """Positive charges imply a cheapest nonempty walk uses at most three edges here."""
    vertices = ("a", "b", "c")
    pairs = tuple(itertools.permutations(vertices, 2))
    for costs in itertools.product(range(3), repeat=len(pairs)):
        edges = [Expert(tmp_path / "missing.so", start, end, price)
                 for (start, end), price in zip(pairs, costs) if price]
        session = Session(edges)
        # Enumerate walks independently of the planner's distance and predecessor tables.
        paths: dict[tuple[str, str], list[tuple[int, tuple[int, ...]]]] = {}
        for size in range(1, 4):
            for path in itertools.product(range(len(edges)), repeat=size):
                if any(edges[i].output_type != edges[j].input_type for i, j in zip(path, path[1:])):
                    continue
                key = edges[path[0]].input_type, edges[path[-1]].output_type
                paths.setdefault(key, []).append((sum(edges[i].cost for i in path), path[::-1]))
        for start, end in itertools.product(vertices, repeat=2):
            best = min(paths.get((start, end), ()), default=None)
            result = session.plan(start, end, budget=6)
            if best is None:
                assert result is None
            else:
                assert result is not None and (result.cost, result.indices[::-1]) == best
                assert session.plan(start, end, budget=best[0] - 1) is None


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
@pytest.mark.parametrize("composed", [False, True])
def test_stream_matches_all_partitions(library: Path, composed: bool) -> None:
    experts = ([Expert(library, "a", "mid"), Expert(library, "mid", "b", 2)] if composed
               else [Expert(library, "a", "b"), Expert(library, "a", "b", 2)])
    observations = [bytes([1 << i]) for i in range(6)]
    for budget in range(12):
        rewards = [-1.] * 6 if composed else [0., 0., 1., -1., 1., 1.]
        reference = Session(experts)
        whole = reference.run(observations, input_type="a", output_type="b", capacity=1,
                              confidence=0.45, budget=budget, feedback=rewards, minimum_cost=composed)
        for cuts in itertools.product([False, True], repeat=5):
            session = Session(experts)
            stream = session.stream(input_type="a", output_type="b", capacity=1,
                                    confidence=0.45, budget=budget, minimum_cost=composed)
            start = paid = attempts = accepted = 0
            for stop, cut in enumerate((*cuts, True), 1):
                if not cut:
                    continue
                assert stream.run([], feedback=[]).spent == 0
                packed = Packed(b"".join(observations[start:stop]), array("q", range(1, stop - start + 1)))
                chunk = stream.run(packed, feedback=rewards[start:stop])
                assert chunk.choices == whole.choices[start:stop]
                for i in range(start, stop):
                    assert chunk.value(i - start) == whole.value(i)
                paid += chunk.spent
                attempts += chunk.attempts
                accepted += chunk.accepted
                assert stream.spent == paid <= budget
                start = stop
            assert (paid, attempts, accepted) == (whole.spent, whole.attempts, whole.accepted)
            for i in range(len(experts)):
                assert session.evidence(i) == reference.evidence(i)


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_stream_commits_only_successful_batches(library: Path) -> None:
    session = Session([Expert(library, "a", "b")])
    stream = session.stream(input_type="a", output_type="b", capacity=1, confidence=0., budget=4)
    workspace = Workspace(2, 1)
    first = stream.run([b"a", b"b"], feedback=[1., 0.], workspace=workspace)
    assert first.value(-1) == b"\x03"
    first.storage[:] = b"xx"
    with pytest.raises(RuntimeError):
        stream.run([b"x", b"yz"], feedback=[1., 1.], workspace=workspace)
    assert stream.spent == 2 and session.evidence(0) == (2, 1.)
    other = session.stream(input_type="a", output_type="b", capacity=1, confidence=0., budget=1)
    assert other.run([b"a"], feedback=[-1.]).value(0) == b"a"
    final = stream.run([b"c", b"d", b"e"], feedback=[1., 1., 1.])
    assert final.value(0) == b"\x60" and final.value(1) == b"\x04"
    assert final.value(2) is None
    assert stream.spent == 4 and session.evidence(0) == (4, 3.)


def test_native_search_retains_routes_across_growth() -> None:
    if native.load("episodes") is None:
        pytest.skip("requires the native episodes extension")
    contract = Contract(("item",) * 64, "item")
    values = b"".join(bytes(range(64)) + bytes([label]) for label in (63, 0, 100))
    ends = array("q", range(1, len(values) + 1))
    targets = array("q", [1, 2, 3])
    enumeration = NativeEnumeration([], [], contract, types=["item"])
    witnesses = NativeWitnessLibrary([], [], contract, types=["item"], fallback_size=1, fallback_work=128)

    kernel = enumeration.experts.kernel
    settings = dict(max_size=1, max_work=128, value_room=1)
    with patch.object(kernel, "enumerate_routes_packed", wraps=kernel.enumerate_routes_packed) as enumerate_routes:
        routes, offsets, counts = enumeration.search(values, ends, targets, room=0, **settings)
        enumerate_routes.assert_called_once()
    with patch.object(kernel, "enumerate_routes_packed", None):
        assert enumeration.search(values, ends, targets, room=0, **settings) == (routes, offsets, counts)
    with patch.object(kernel, "enumerate_routes", wraps=kernel.enumerate_routes) as bounded:
        assert enumeration.search(values, ends, targets, room=len(targets), **settings) == (routes, offsets, counts)
        bounded.assert_called_once()
    assert list(routes) == [-64, -1]
    assert list(offsets) == [1, 2, 2]
    assert list(counts) == [128, 64, 64, 64, 0, 2, 1, 1, 1, 0, 128, 64, 64, 64, 0]
    kernel = witnesses.experts.kernel
    with patch.object(kernel, "search_witnesses_packed", wraps=kernel.search_witnesses_packed) as search:
        assert witnesses.search(values, ends, targets, depth=2, expansions=100, room=0) == (routes, offsets)
        search.assert_called_once()

    with pytest.raises(kernel.EpisodeError):
        witnesses.search(values, ends, array("q", [1 << 62]), depth=2, expansions=100, room=0)

    settings = dict(max_depth=2, max_expansions=100, max_work=512)
    with patch.object(kernel, "fit_witnesses_packed", wraps=kernel.fit_witnesses_packed) as fit:
        fitted, fitted_ends, spent = witnesses.fit(values, ends, targets, room=0, **settings)
        fit.assert_called_once()
    assert (fitted, fitted_ends) == (routes, offsets)
    with patch.object(kernel, "fit_witnesses_packed", None):
        assert witnesses.fit(values, ends, targets, **settings) == (fitted, fitted_ends, spent)

    routes, offsets, counts = enumeration.search(
        values, ends, targets, max_size=1, max_work=4, value_room=1, room=0)
    assert list(routes) == [-1]
    assert list(offsets) == [0, 1, 1]
    assert list(counts) == [4, 2, 2, 2, 1, 2, 1, 1, 1, 0, 4, 2, 2, 2, 1]


def test_native_search_deduplicates_only_complete_results_of_the_same_type() -> None:
    if native.load("episodes") is None:
        pytest.skip("requires the native episodes extension")
    contract = Contract(("other", "item", "item", "item", "item"), "item")
    search = NativeEnumeration([], [], contract, types=["other", "item"])
    # The first input matches both labels but has the wrong type. The next
    # three coincide. Only the last input matches on the second example.
    values = b"aaaaaa" + b"bcccbb"
    ends = array("q", range(1, len(values) + 1))
    for budget, expected, counts in ((14, [], [14, 5, 9, 2, 1]), (15, [-5], [15, 5, 10, 3, 0])):
        routes, offsets, work = search.search(
            values, ends, array("q", [2]), max_size=1, max_work=budget, value_room=1, room=0)
        assert list(routes) == expected
        assert list(offsets) == [len(expected)]
        assert list(work) == counts


def test_native_search_rejects_slot_only_library_without_a_slot_contract(tmp_path: Path) -> None:
    compiler, runtime = os.getenv("ELISA_STAGE1"), os.getenv("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to build the slot expert")
    library = tmp_path / "slots.so"
    native.build_expert(Path(compiler), HERE / "slots.elisa", Path(runtime), library)
    declaration = Declaration("sample.unary", "source", "result")
    declaration.manifest = replace(declaration.manifest, effects=frozenset())
    search = NativeEnumeration([declaration], [library], declaration.manifest.contract,
                               types=("source", "result"))
    with pytest.raises(RuntimeError) as unavailable:
        search.search(b"ab", array("q", [1, 2]), array("q", [1]), max_size=2, max_work=200, value_room=2)
    assert getattr(unavailable.value, "code") == 3


def test_native_witness_search_refuses_a_rule_phase_no_phase_has(library: Path) -> None:
    declaration = Declaration("sample.unary", "source", "result")
    declaration.manifest = replace(declaration.manifest, effects=frozenset())
    witnesses = NativeWitnessLibrary([declaration], [library], declaration.manifest.contract,
                                     types=("source", "result"))
    arguments = dict(depth=2, expansions=200, room=2)
    route, _ = witnesses.search(b"aba", array("q", [2, 3]), array("q", [1]), **arguments)
    assert list(route) == [0, -1]
    # The first rule record names its phase third; 3 is no phase.
    columns = witnesses._fixed[len(witnesses.experts.paths) + 1]
    assert len(columns) > 2 and columns[2] in (0, 1, 2)
    columns[2] = 3
    with pytest.raises(RuntimeError) as refused:
        witnesses.search(b"aba", array("q", [2, 3]), array("q", [1]), **arguments)
    assert getattr(refused.value, "code") == 1


@pytest.mark.parametrize("room", [1, 2])
def test_native_search_unary_response_bounds(library: Path, room: int) -> None:
    declaration = Declaration("sample.unary", "source", "result")
    declaration.manifest = replace(declaration.manifest, effects=frozenset())
    search = NativeEnumeration([declaration], [library], declaration.manifest.contract,
                               types=("source", "result"))
    # The unary fixture reports an oversized answer when the message does not fit.
    route, offsets, counts = search.search(
        b"aba", array("q", [2, 3]), array("q", [1]), max_size=2, max_work=200, value_room=room)
    assert list(route) == ([0, -1] if room == 2 else [])
    assert list(offsets) == [len(route)]
    assert counts[-1] == 0


@pytest.mark.parametrize("inputs,label,room", [
    ((), b"*", 1),
    ((b"\x02",), b"\x03", 1),
    ((b"ab", b"c", b"def"), b"acd", 3),
    ((b"ab", b"c", b"def"), b"acd", 2),
])
def test_native_search_port_boundaries(port_library: Path, inputs: tuple[bytes, ...], label: bytes, room: int) -> None:
    kinds = tuple(f"item{index}" for index in range(len(inputs)))
    declaration = Declaration("sample.ports", kinds, "result")
    declaration.manifest = replace(declaration.manifest, effects=frozenset())
    search = NativeEnumeration([declaration], [port_library], declaration.manifest.contract,
                               types=(*kinds, "result"))
    values = (*inputs, label)
    ends = array("q", itertools.accumulate(map(len, values)))
    route, offsets, counts = search.search(
        b"".join(values), ends, array("q", [1]), max_size=len(values), max_work=200, value_room=room)
    # The fixture declines when the output cannot hold one byte per port.
    expected = [] if room < len(inputs) else [0, *range(-1, -len(values), -1)]
    assert list(route) == expected
    assert list(offsets) == [len(expected)]
    assert counts[-1] == 0


def test_enumeration_buffer_bound_includes_type_bindings(port_library: Path) -> None:
    declaration = Declaration("sample.polymorphic", "?value", "box[?value]")
    declaration.manifest = replace(declaration.manifest, effects=frozenset())
    search = NativeEnumeration([declaration], [port_library], Contract(("item",), "box[item]"),
                               types=("item", "box[item]"))
    kernel = search.experts.kernel
    args = b"\x02\x03", array("q", [1, 2]), array("q", [1])
    settings = dict(max_size=2, max_work=200, value_room=1)
    with patch.object(kernel, "enumerate_routes_packed", wraps=kernel.enumerate_routes_packed) as packed:
        reference = search.search(*args, room=3, **settings)
        packed.assert_called_once()
    with patch.object(kernel, "enumerate_routes", wraps=kernel.enumerate_routes) as bounded:
        assert search.search(*args, room=4, **settings) == reference
        assert len(bounded.call_args.args[-3]) == 4
        bounded.assert_called_once()
    assert list(reference[0]) == [0, 0, -1]


@pytest.fixture(scope="module")
def fp64_rows_library(tmp_path_factory: pytest.TempPathFactory) -> Path:
    directory = tmp_path_factory.mktemp("float-rows")
    target = directory / "fp64_rows.so"
    obj = compile_object("fp64_rows", directory)
    subprocess.run(["cc", "-dynamiclib" if sys.platform == "darwin" else "-shared",
                    obj, "-o", target], check=True, timeout=10)
    return target


@pytest.fixture(scope="module")
def fp64_map_rows_library(tmp_path_factory: pytest.TempPathFactory) -> Path:
    directory = tmp_path_factory.mktemp("mapped-float-rows")
    target = directory / "fp64_map_rows.so"
    obj = compile_object("fp64_map_rows", directory)
    subprocess.run(["cc", "-dynamiclib" if sys.platform == "darwin" else "-shared",
                    obj, "-o", target], check=True, timeout=10)
    return target


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_fitting_observes_a_prepared_mapped_graph(
        fp64_map_rows_library: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    from struct import pack

    from nca.learning.numeric import regression_direction_packed
    from nca.learning.observations import GraphFloatRows
    from nca.learning.projections import PolynomialRegressionFitting, fit_graph_regression_projection

    input_type, output_type = "seq[input-field]", "mapped-observation"
    measurement = Declaration("mapped-measurement", input_type, output_type)
    library = PortExpert(fp64_map_rows_library)
    session = GraphSession([
        (Declaration("negate-field", "input-field", "negative-field"), library),
        (Declaration("swap-fields", "seq[negative-field]", output_type), library),
    ], [input_type], [output_type])
    handle = session.planner.type_handle
    session.planner.run(array("q", [handle(input_type)]), array("q", [1, handle(output_type), 4]))
    points = [(x, y) for x in (-1.0, 0.0, 1.0) for y in (-1.0, 0.0, 1.0)]
    steps = len(points)
    payload = b"".join(framed_sequence(pack("<d", x), pack("<d", y)) for x, y in points)
    inputs = Packed(payload, array("q", range(40, len(payload) + 1, 40)))

    def prepare(budget: int, scratch: int = 80) -> PreparedGraph:
        return session.prepare_graph_maps(0, steps=steps, output_type=output_type, capacity=24,
            budget=budget, confidence=1.0, scratch=bytearray(scratch), map_scratch=bytearray(16),
            map_capacity=40, source_capacity=40, leaf_capacity=8)

    graph = prepare(3 * steps)
    source = GraphFloatRows(graph, width=2)
    rows = source.observe(inputs)
    assert tuple(rows) == tuple(value for x, y in points for value in (-y, -x))
    linear = array("d", (2.0 * x - 3.0 * y + 1.0 for x, y in points))
    polynomial = array("d", (x * y - 2.0 * y + 3.0 for x, y in points))
    expected_centered = regression_direction_packed(rows, linear, 2)
    fitting = PolynomialRegressionFitting(measurement, dimension=2, max_degree=4, max_terms=30,
        max_error=1e-9, lifting_cost=0, projection_cost=0)
    expected_polynomial = fitting.fit(rows, polynomial)

    def reject_separate_observations(self: GraphFloatRows, packed: Packed) -> Never:
        raise AssertionError("mapped graph fit ran observation and fitting separately")

    monkeypatch.setattr(GraphFloatRows, "observe", reject_separate_observations)
    fitted = fit_graph_regression_projection(measurement, source, inputs, linear, projection_cost=0)
    assert fitted is not None and fitted.direction == expected_centered == pytest.approx((3.0, -2.0))
    assert graph.result()[:3] == (3 * steps, 3 * steps, steps)
    candidates = fitting.fit_graph(source, inputs, polynomial)
    assert len(candidates) == len(expected_polynomial) == 2
    assert [entry.constructors for entry in candidates] == [entry.constructors for entry in expected_polynomial]
    assert graph.result()[:3] == (3 * steps, 3 * steps, steps)

    limited = prepare(3 * (steps - 1))
    with pytest.raises(ValueError, match="one complete finite FP64 row"):
        fitting.fit_graph(GraphFloatRows(limited, width=2), inputs, polynomial)
    assert limited.result().accepted == steps - 1
    invalid = prepare(3 * steps, scratch=79)
    kernel = native.load("episodes")
    assert kernel is not None
    with pytest.raises(kernel.EpisodeError) as rejected:
        fit_graph_regression_projection(measurement, GraphFloatRows(invalid, width=2), inputs,
                                        linear, projection_cost=0)
    assert rejected.value.code == 7
    with pytest.raises(RuntimeError, match="execute the prepared graph"):
        invalid.result()
    linear[-1] = float("nan")
    with pytest.raises(ValueError, match="regression fit requires finite observations"):
        fit_graph_regression_projection(measurement, source, inputs, linear, projection_cost=0)
    assert graph.result().accepted == steps


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_fitting_observes_a_prepared_graph(fp64_rows_library: Path) -> None:
    from struct import Struct

    from nca.effects import EffectDenied

    from nca.learning.observations import GraphFloatRows
    from nca.learning.projections import PolynomialRegressionFitting, fit_graph_regression_projection

    measurement = Declaration("column-swap", "source", "observation")
    measurement.manifest = replace(measurement.manifest, effects=frozenset())
    session = GraphSession([(measurement, PortExpert(fp64_rows_library))], ["source"], ["observation"],
                           allow=frozenset())
    handle = session.planner.type_handle
    session.planner.run(array("q", [handle("source")]), array("q", [1, handle("observation"), 3]))
    points = [(x, y) for x in (-1.0, 0.0, 1.0) for y in (-1.0, 0.0, 1.0)]
    steps = len(points)

    def prepare(budget: int) -> PreparedGraph:
        return session.prepare(0, steps=steps, output_type="observation", capacity=24,
                               budget=budget, confidence=1., scratch=bytearray(16))

    layout = Struct("<dd")
    data = bytearray(b"".join(layout.pack(x, y) for x, y in points))
    inputs = Packed(data, array("q", range(16, len(data) + 1, 16)))
    feedback = array("d", (x * y + y + 3.0 for x, y in points))
    fitting = PolynomialRegressionFitting(measurement, dimension=2, max_degree=4, max_terms=30,
        max_error=1e-9, lifting_cost=0, projection_cost=0)
    graph = prepare(steps)
    source = GraphFloatRows(graph, width=2)
    assert source.contract == measurement.manifest.contract
    assert tuple(source.observe(inputs)) == tuple(value for x, y in points for value in (y, x))
    linear = array("d", (2.0 * y - 3.0 * x + 1.0 for x, y in points))
    centered = fit_graph_regression_projection(measurement, source, inputs, linear, projection_cost=0)
    reference = fit_graph_regression_projection(measurement, source, inputs, memoryview(linear), projection_cost=0)
    assert centered is not None and reference is not None
    assert centered.direction == reference.direction == pytest.approx((2.0, -3.0))
    assert centered.constructor == reference.constructor
    assert fit_graph_regression_projection(measurement, source, inputs,
        array("d", [1.0]) * steps, projection_cost=0) is None
    with pytest.raises(ValueError, match="matching contracts and rows"):
        fit_graph_regression_projection(measurement, source, inputs, linear[:-1], projection_cost=0)
    expected = fitting.fit(array("d", (value for x, y in points for value in (y, x))), feedback)
    actual = fitting.fit_graph(source, inputs, feedback)
    rows = [(point,) for point in points]
    targets = list(feedback)
    measurement.manifest = replace(measurement.manifest, effects=None)
    with pytest.raises(EffectDenied):
        fitting.fit_graph_rows(source, rows, targets, input_width=2)
    measurement.manifest = replace(measurement.manifest, effects=frozenset())
    with patch.object(graph, "_all_pure", False), pytest.raises(EffectDenied, match="registered expert"):
        fitting.fit_graph_rows(source, rows, targets, input_width=2)
    encoded, copied = source.pack_unary(rows, targets, input_width=2)
    assert encoded.data == data and encoded.ends == inputs.ends and copied == feedback
    from_rows = fitting.fit_graph_rows(source, rows, targets, input_width=2)
    assert [entry.constructors for entry in from_rows] == [entry.constructors for entry in expected]
    for invalid in [(), (points[0], points[0]), ((0.0,),), ((0.0, float("nan")),), ((1, 2),), ([1.0, 2.0],)]:
        with pytest.raises(ValueError, match="finite floats"):
            fitting.fit_graph_rows(source, [*rows[:-1], invalid], targets, input_width=2)
    with pytest.raises(ValueError, match="finite float feedback"):
        fitting.fit_graph_rows(source, rows, [*targets[:-1], float("inf")], input_width=2)
    with pytest.raises(ValueError, match="aligned"):
        fitting.fit_graph_rows(source, rows[:-1], targets, input_width=2)
    with pytest.raises(ValueError, match="aligned"):
        fitting.fit_graph_rows(source, rows, targets, input_width=0)
    assert len(actual) == len(expected) == 2
    assert [entry.constructors for entry in actual] == [entry.constructors for entry in expected]
    assert [entry.constructors for entry in fitting.fit_graph(source, inputs, memoryview(feedback))] == [
        entry.constructors for entry in expected]
    assert graph.result()[:3] == (steps, steps, steps)
    with pytest.raises(ValueError, match="complete finite"):
        fitting.fit_graph(GraphFloatRows(prepare(steps - 1), width=2), inputs, feedback)
    with pytest.raises(ValueError, match="matching contracts and rows"):
        fitting.fit_graph(source, inputs, feedback[:-1])
    wrong = Declaration("unrelated", "other", "observation")
    mismatched = PolynomialRegressionFitting(wrong, dimension=2, max_degree=4, max_terms=30,
        max_error=1e-9, lifting_cost=0, projection_cost=0)
    with pytest.raises(ValueError, match="matching contracts and rows"):
        mismatched.fit_graph(source, inputs, feedback)
    # A corrupted FP64 encoding is rejected, and replacing the row permits a retry.
    data[:16] = layout.pack(float("nan"), 0.0)
    with pytest.raises(ValueError, match="complete finite"):
        fit_graph_regression_projection(measurement, source, inputs, linear, projection_cost=0)
    assert graph.result()[:3] == (steps, steps, steps)
    with pytest.raises(ValueError, match="complete finite"):
        fitting.fit_graph(source, inputs, feedback)
    assert graph.result()[:3] == (steps, steps, steps)
    data[:16] = layout.pack(*points[0])
    invalid_feedback = array("d", feedback)
    invalid_feedback[-1] = float("nan")
    with pytest.raises(ValueError, match="regression fit requires finite observations"):
        fit_graph_regression_projection(measurement, source, inputs, invalid_feedback, projection_cost=0)
    assert graph.result()[:3] == (steps, steps, steps)
    with pytest.raises(ValueError, match="polynomial fit requires aligned finite data"):
        fitting.fit_graph(source, inputs, invalid_feedback)
    assert graph.result()[:3] == (steps, steps, steps)
    episodes = native.load("episodes")
    assert episodes is not None
    with pytest.raises(episodes.EpisodeError):
        fitting.fit_graph(source, Packed(data, array("q", [16])), feedback)
    with pytest.raises(RuntimeError, match="execute the prepared graph"):
        graph.result()
    assert [entry.constructors for entry in fitting.fit_graph(source, inputs, feedback)] == [
        entry.constructors for entry in expected]


@pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
def test_fp64_observation_reader_checks_layout_and_keeps_signed_zero() -> None:
    from struct import pack

    episodes = native.load("episodes")
    if episodes is None:
        pytest.skip("needs native episodes")
    data = pack("<dd", -0.0, 5e-324) + b"padding!" + pack("<dd", -3.0, 7.0)
    lengths = array("q", [16, 16])
    output = array("d", [0.0] * 4)
    # The second row can be preceded by padding but both full strides must exist.
    for payload, sizes, stride, width in (
        (data, lengths, 24, 2), (data + b"padding!", lengths, 24, 0),
        (data + b"padding!", lengths, 8, 2), (data + b"padding!", array("q", [16]), 24, 2),
    ):
        with pytest.raises(episodes.EpisodeError) as error:
            episodes.read_f64_observations(payload, sizes, stride, width, output)
        assert error.value.code == 1
    data += b"padding!"
    with pytest.raises(episodes.EpisodeError) as error:
        episodes.read_f64_observations(data, array("q", [16, 8]), 24, 2, output)
    assert error.value.code == 2
    assert output == array("d", [0.0] * 4)
    episodes.read_f64_observations(data, lengths, 24, 2, output)
    assert pack("<dddd", *output) == pack("<dddd", -0.0, 5e-324, -3.0, 7.0)


def test_standalone_graph_to_polynomial_fit(fp64_rows_library: Path) -> None:
    runtime = os.environ.get("ELISA_RUNTIME_OBJ")
    if not runtime:
        pytest.skip("set ELISA_RUNTIME_OBJ to link the standalone test")
    directory = fp64_rows_library.parent
    obj = compile_object("fp64_pipeline", directory)
    program = directory / "fp64_pipeline"
    subprocess.run(["cc", obj, runtime, "-ldl", "-lm", "-o", program], check=True, timeout=10)
    subprocess.run([program], cwd=directory, check=True, timeout=5)
