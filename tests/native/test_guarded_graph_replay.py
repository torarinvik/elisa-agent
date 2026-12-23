"""Native guarded publication compiles the catalog's own affected plans."""

import os
from array import array
from dataclasses import replace
from pathlib import Path
from typing import Never

import pytest

from nca import native
from nca.abi import Contract, Manifest, Message
from nca.effects import effect_scope, expert_scope
from nca.episodes import GraphSession, Packed, PortExpert
from nca.evidence import benchmark, evaluation
from nca.memory import MemoryRecord, record_store
from nca.planner import Apply, Given, Plan
from nca.retention import routes as route_module
from nca.retention.graph import GraphReplayBinding, PreparedGraphReplay, ReplayPayload, exact_bytes
from nca.retention.native import PayloadSlices
from nca.retention.routes import ProtectedRoute, ReplayContext, RouteCatalog
from nca.router import Router
from nca.runtime import BudgetExceeded
from test_episodes import library as library, port_library as port_library

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")


class Version:
    def __init__(self, name: str, inputs: tuple[str, ...], output: str, version: str = "1") -> None:
        self.manifest = Manifest(name, version, Contract(inputs, output), effects=frozenset())

    def invoke(self, *values: object) -> Never:
        raise AssertionError("guarded replay invoked a host implementation")


@pytest.mark.parametrize("polymorphic", [False, True])
def test_guard_uses_native_retained_pages_and_keeps_current_successes(
        tmp_path: Path, library: Path, port_library: Path, monkeypatch: pytest.MonkeyPatch,
        polymorphic: bool) -> None:
    feature = "feature[input]" if polymorphic else "feature"
    first = Version("read", ("?item" if polymorphic else "input",), "feature[?item]" if polymorphic else feature)
    current = Version("finish", (feature,), "output")
    worse = Version("finish", (feature,), "output", "2")
    same = Version("finish", (feature,), "output", "3")
    abi1, abi2 = PortExpert(library, abi=1), PortExpert(port_library)
    binding = GraphReplayBinding({first.manifest.ref: abi1, current.manifest.ref: abi1,
                                  worse.manifest.ref: abi2, same.manifest.ref: abi1},
                                 capacity=1, scratch_bytes=2, batch_cases=1)
    codec = ReplayPayload("input", PayloadSlices(slice(0, 1), slice(1, 2)))
    prefix = Apply(first, (Given("input", 0),), binding=(("item", "input"),) if polymorphic else ())
    route = ProtectedRoute("root", ("input",), Apply(current, (prefix,)),
                           codec, exact_bytes, graph_replay=binding)
    store = record_store(tmp_path / "records.bin", capacity_bytes=4096, read_effect="read", write_effect="write")
    try:
        with effect_scope(frozenset({"read", "write"})), expert_scope(frozenset({"read", "write"})):
            refs = tuple(store.append(MemoryRecord("case", value, "source", float(i)))
                         for i, value in enumerate((b"aa", b"bb", b"cc")))
            claim = evaluation("root", benchmark(refs), (False, False, False), "lab", records=refs)
            original = RouteCatalog((route,), (claim,))

            def host_decode(*args: object) -> Never:
                raise AssertionError("packed projection retrieved decoded record objects")

            monkeypatch.setattr(type(store), "get", host_decode)
            monkeypatch.setattr(type(store), "get_many", host_decode)
            monkeypatch.setattr(type(store), "_payload_columns", host_decode)
            monkeypatch.setattr(store.store._kernel, "replay_indexed_graphs", host_decode)
            router = Router(original)
            replay = ReplayContext(store, {"lab"}, max_cases=3, budget=2, cost_budget=2, max_losses=1)
            missing = Version("finish", (feature,), "output", "unregistered")
            with pytest.raises(ValueError, match="no registered graph replay port"):
                router.replace_experts(((current, missing),), replay)
            with pytest.raises(BudgetExceeded, match="budget of 1 invocation"):
                router.replace_experts(((current, same),), ReplayContext(store, {"lab"}, max_cases=3, budget=1))
            assert router.catalog is original
            rejected = router.replace_experts(((current, worse),), replay)
            assert rejected.retained.accepted
            assert not rejected.current.accepted
            assert rejected.current.routes[0].losses == 3
            assert rejected.current.routes[0].records == refs
            assert rejected.current.routes[0].outcomes == (False, False, False)
            assert router.catalog is original
            accepted = router.replace_experts(((current, same),), replay)
            assert accepted.accepted and router.catalog is accepted.catalog
            assert accepted.retained.routes[0].wins == 3
            assert accepted.retained.routes[0].outcomes == (True, True, True)
            assert router.catalog.routes["root"].plan.module is same
            store.remove(refs[-1])
            with pytest.raises(KeyError) as absent:
                router.replace_experts(((same, current),), replay)
            assert absent.value.args == (refs[-1],)
            assert router.catalog is accepted.catalog
    finally:
        store.close()


def test_native_admission_checks_candidate_budgets_before_indexed_lookup(tmp_path: Path, port_library: Path) -> None:
    expert = Version("flip", ("input",), "input")
    binding = GraphReplayBinding({expert.manifest.ref: PortExpert(port_library)}, capacity=1, scratch_bytes=1)
    given = Given("input", 0)
    codec = ReplayPayload("input", PayloadSlices(slice(0, 1), slice(1, 2)))
    route = ProtectedRoute("root", ("input",), given, codec, exact_bytes, graph_replay=binding)
    proposal = {"root": Apply(expert, (given,))}
    store = record_store(tmp_path / "records.bin", capacity_bytes=4096, read_effect="read", write_effect="write")
    try:
        with effect_scope(frozenset({"read", "write"})), expert_scope(frozenset({"read", "write"})):
            record = store.append(MemoryRecord("case", b"AA", "source", 0))
            claim = evaluation("root", benchmark((record,)), (True,), "lab", records=(record,))
            catalog = RouteCatalog((route,), (claim,))
            store.remove(record)
            with pytest.raises(BudgetExceeded, match="budget of 0 invocations"):
                catalog.replan(proposal, store, {"lab"}, max_cases=1, budget=0)
            with pytest.raises(BudgetExceeded, match="cost budget of 0"):
                catalog.replan(proposal, store, {"lab"}, max_cases=1, budget=1, cost_budget=0)
            assert catalog.routes["root"].plan is given
    finally:
        store.close()


def test_multi_route_admission_checks_all_proposals_before_replaying(tmp_path: Path, port_library: Path,
                                                                   monkeypatch: pytest.MonkeyPatch) -> None:
    current = Version("flip", ("input",), "output")
    proposal = Version("flip", ("input",), "output", "2")
    absent = Version("flip", ("input",), "output", "unregistered")
    port = PortExpert(port_library)
    binding = GraphReplayBinding({expert.manifest.ref: port for expert in (current, proposal)},
                                 capacity=1, scratch_bytes=1)
    codec = ReplayPayload("input", PayloadSlices(slice(0, 1), slice(1, 2)))
    givens = (Given("input", 0),)
    anchors = ("root#first", "root#second")
    routes = tuple(ProtectedRoute(anchor, ("input",), Apply(current, givens), codec, exact_bytes,
                                  graph_replay=binding) for anchor in anchors)
    store = record_store(tmp_path / "records.bin", capacity_bytes=4096, read_effect="read", write_effect="write")
    try:
        with effect_scope(frozenset({"read", "write"})), expert_scope(frozenset({"read", "write"})):
            record = store.append(MemoryRecord("case", b"A@", "source", 0))
            claims = tuple(evaluation(anchor, benchmark((record,)), (True,), "lab", records=(record,))
                           for anchor in anchors)
            catalog = RouteCatalog(routes, claims)

            def unexpected_replay(*args: object) -> Never:
                raise AssertionError("a route was replayed before all proposals passed preparation")

            with monkeypatch.context() as patch:
                patch.setattr(store.store._kernel, "replay_indexed_graphs", unexpected_replay)
                patch.setattr(store.store._kernel, "admit_indexed_graph", unexpected_replay)
                with pytest.raises(ValueError, match="no registered graph replay port"):
                    catalog.replan({anchors[0]: Apply(proposal, givens), anchors[1]: Apply(absent, givens)},
                                   store, {"lab"}, max_cases=2, budget=1)
            accepted = catalog.replan(dict.fromkeys(anchors, Apply(proposal, givens)), store, {"lab"},
                                      max_cases=2, budget=1)
            assert accepted.accepted and accepted.affected == anchors
            assert all(result.outcomes == (True,) for result in accepted.current.routes)
    finally:
        store.close()


def test_single_indexed_update_uses_native_types_and_updates_dependencies(
        tmp_path: Path, port_library: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    old = Version("flip", ("input",), "output")
    new = Version("flip", ("input",), "output", "2")
    wrong = Version("wrong", ("different",), "output")
    port = PortExpert(port_library)
    binding = GraphReplayBinding({expert.manifest.ref: port for expert in (old, new, wrong)},
                                 capacity=1, scratch_bytes=1)
    codec = ReplayPayload("input", PayloadSlices(slice(0, 1), slice(1, 2)))
    inputs = (Given("input", 0),)
    anchors = ("root#first", "root#second")
    routes = tuple(ProtectedRoute(anchor, ("input",), Apply(old, inputs), codec, exact_bytes, graph_replay=binding)
                   for anchor in anchors)
    store = record_store(tmp_path / "records.bin", capacity_bytes=4096, read_effect="read", write_effect="write")
    try:
        with effect_scope(frozenset({"read", "write"})), expert_scope(frozenset({"read", "write"})):
            record = store.append(MemoryRecord("case", b"A@", "source", 0))
            claims = tuple(evaluation(anchor, benchmark((record,)), (True,), "lab", records=(record,))
                           for anchor in anchors)
            catalog = RouteCatalog(routes, claims)

            def unexpected_host_inference(*args: object) -> Never:
                raise AssertionError("native indexed publication repeated the host type check")

            monkeypatch.setattr(route_module, "infer", unexpected_host_inference)
            with pytest.raises(ValueError, match="protected route is not well typed"):
                catalog.replan({anchors[0]: Apply(wrong, inputs)}, store, {"lab"}, max_cases=1, budget=1)
            proposal = {anchors[0]: Apply(new, inputs)}
            with pytest.raises(ValueError, match="trusted evaluation"):
                catalog.replan(proposal, store, {"other-lab"}, max_cases=1, budget=1)
            with pytest.raises(ValueError, match="exceeds case budget"):
                catalog.replan(proposal, store, {"lab"}, max_cases=0, budget=1)
            admitted = catalog.replan(proposal, store, {"lab"}, max_cases=1, budget=1)
            assert admitted.accepted and admitted.catalog.routes[anchors[1]] is routes[1]
            _, _, tape = admitted.catalog._graph_tapes[anchors[0]]
            expected = binding.compile(proposal[anchors[0]], (new,), ("input",), budget=1, cost_budget=None)
            assert tape._program.readonly and isinstance(tape._program.obj, bytes)
            assert tape._program.tobytes() == expected._program.tobytes()
            reverted = admitted.catalog.replan({anchors[0]: routes[0].plan}, store, {"lab"}, max_cases=1, budget=1)
            assert reverted.accepted and reverted.current.routes[0].outcomes == (True,)
            assert reverted.current.routes[0].outcomes is admitted.current.routes[0].outcomes
            assert admitted.catalog.dependents(old) == {anchors[1]}
            assert admitted.catalog.dependents(new) == {anchors[0]}
            assert catalog.dependents(old) == set(anchors) and not catalog.dependents(new)
            both = admitted.catalog.replan({anchors[1]: Apply(new, inputs)}, store, {"lab"}, max_cases=1, budget=1)
            assert both.accepted and both.catalog.dependents(new) == set(anchors)
            assert not both.catalog.dependents(old)
            old.manifest = replace(old.manifest, cost=2)
            both.catalog.validate_versions()
    finally:
        store.close()


def test_indexed_publication_rejects_manifest_drift_during_native_replay(
        tmp_path: Path, port_library: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    old = Version("flip", ("input",), "output")
    new = Version("flip", ("input",), "output", "2")
    port = PortExpert(port_library)
    binding = GraphReplayBinding({expert.manifest.ref: port for expert in (old, new)}, capacity=1, scratch_bytes=1)
    codec = ReplayPayload("input", PayloadSlices(slice(0, 1), slice(1, 2)))
    route = ProtectedRoute("root", ("input",), Apply(old, (Given("input", 0),)), codec, exact_bytes, graph_replay=binding)
    store = record_store(tmp_path / "records.bin", capacity_bytes=4096, read_effect="read", write_effect="write")
    try:
        with effect_scope(frozenset({"read", "write"})), expert_scope(frozenset({"read", "write"})):
            record = store.append(MemoryRecord("case", b"A@", "source", 0))
            claim = evaluation("root", benchmark((record,)), (True,), "lab", records=(record,))
            catalog = RouteCatalog((route,), (claim,))
            router = Router(catalog)
            admit = store.store._kernel.admit_indexed_graph
            context = ReplayContext(store, {"lab"}, max_cases=1, budget=1)

            def drift(*args: object) -> dict[str, object]:
                result = admit(*args)
                assert result["verdict"]["accepted"]
                new.manifest = replace(new.manifest, cost=2)
                return result

            monkeypatch.setattr(store.store._kernel, "admit_indexed_graph", drift)
            with pytest.raises(ValueError, match="proposed expert manifest changed during replay"):
                router.replace_experts(((old, new),), context)
            assert router.catalog is catalog and catalog.routes["root"] is route
    finally:
        store.close()


@pytest.mark.parametrize("failure", ["short payload", "storage budget", "graph scratch"])
def test_indexed_graph_errors_preserve_the_catalog(tmp_path: Path, port_library: Path, failure: str,
                                                   monkeypatch: pytest.MonkeyPatch) -> None:
    current = Version("flip", ("input",), "output")
    proposal = Version("flip", ("input",), "output", "2")
    port = PortExpert(port_library)
    binding = GraphReplayBinding({expert.manifest.ref: port for expert in (current, proposal)},
                                 capacity=1, scratch_bytes=0 if failure == "graph scratch" else 1)
    codec = ReplayPayload("input", PayloadSlices(slice(0, 1), slice(1, 2)))
    route = ProtectedRoute("root", ("input",), Apply(current, (Given("input", 0),)),
                           codec, exact_bytes, graph_replay=binding)
    store = record_store(tmp_path / "records.bin", capacity_bytes=4096, read_effect="read", write_effect="write")
    try:
        with effect_scope(frozenset({"read", "write"})), expert_scope(frozenset({"read", "write"})):
            record = store.append(MemoryRecord("case", b"A" if failure == "short payload" else b"A@", "source", 0))
            claim = evaluation("root", benchmark((record,)), (True,), "lab", records=(record,))
            catalog = RouteCatalog((route,), (claim,))
            router = Router(catalog)
            context = ReplayContext(store, {"lab"}, max_cases=1, budget=1)
            if failure == "storage budget":
                monkeypatch.setattr(store, "_budget", 0)
                expected = BufferError
            elif failure == "graph scratch":
                expected = native.load("episodes").EpisodeError
            else:
                expected = ValueError
            with pytest.raises(expected) as raised:
                router.replace_experts(((current, proposal),), context)
            if failure == "graph scratch":
                assert raised.value.code == 7
                assert raised.value.variant == "ResourceLimit"
            elif failure == "short payload":
                assert "must be nonempty" in str(raised.value)
            assert router.catalog is catalog
    finally:
        store.close()


def test_native_replan_preserves_the_explicit_order_of_ports(tmp_path: Path, port_library: Path) -> None:
    expert = Version("join", ("right", "left"), "output")
    reversed_ports = Version("reordered", ("left", "right"), "output")
    binding = GraphReplayBinding({module.manifest.ref: PortExpert(port_library)
                                  for module in (expert, reversed_ports)}, capacity=2, scratch_bytes=2)
    plan = Apply(expert, (Given("right", 1), Given("left", 0)))
    alternative = Apply(reversed_ports, (Given("left", 0), Given("right", 1)))

    def decode(record: MemoryRecord) -> tuple[tuple[Message, Message], bytes]:
        payload = record.payload
        return (Message("left", payload[:1], record.producer),
                Message("right", payload[1:2], record.producer)), payload[2:]

    route = ProtectedRoute("root", ("left", "right"), plan, decode, exact_bytes, graph_replay=binding)
    store = record_store(tmp_path / "records.bin", capacity_bytes=4096, read_effect="read", write_effect="write")
    try:
        with effect_scope(frozenset({"read", "write"})), expert_scope(frozenset({"read", "write"})):
            case = store.append(MemoryRecord("case", b"ABBA", "source", 0))
            catalog = RouteCatalog((route,), (evaluation("root", benchmark((case,)), (True,), "lab", records=(case,)),))
            update = catalog.replan({"root": alternative}, store, {"lab"}, max_cases=1, budget=1)
            assert not update.accepted
            assert update.catalog is catalog and update.current.routes[0].losses == 1
    finally:
        store.close()


def test_explicit_witness_preserves_polymorphism_and_counts_shared_occurrences(port_library: Path) -> None:
    lifting = Version("lift", ("?value",), "marked[?value]")
    joining = Version("join", ("marked[input]", "marked[input]"), "output")
    shared = Apply(lifting, (Given("input", 0),), binding=(("value", "input"),))
    plan = Apply(joining, (shared, shared))
    port = PortExpert(port_library)
    session = GraphSession([(lifting, port), (joining, port)], ["input"], ["output"], allow=frozenset())
    options = dict(steps=1, capacity=2, confidence=1.0, scratch=bytearray(3), intermediate_capacity=1)
    with pytest.raises(BudgetExceeded, match="2 invocations"):
        session.prepare_plan(plan, budget=2, **options)
    with pytest.raises(BudgetExceeded, match="cost budget"):
        session.prepare_plan(plan, budget=3, cost_budget=2, **options)
    prepared = session.prepare_plan(plan, budget=3, cost_budget=3, **options)
    result = prepared.run(Packed(b"A", array("q", [1])))
    assert result.attempts == 3 and result.value(0) == b"@@"
    other = Version("lift", ("?value",), "marked[?value]")
    foreign = Apply(joining, (shared, Apply(other, shared.args, binding=shared.binding)))
    with pytest.raises(ValueError, match="exact expert"):
        session.prepare_plan(foreign, budget=3, **options)


def test_native_explicit_preparation_bounds_expansion_and_batch_price(port_library: Path) -> None:
    joining = Version("join", ("input", "input"), "input")
    leaf = Given("input", 0)
    plan: Plan = leaf
    for _ in range(40):
        plan = Apply(joining, (plan, plan))
    session = GraphSession([(joining, PortExpert(port_library))], ["input"], ["input"])
    options = dict(steps=2, capacity=2, confidence=1.0, scratch=bytearray(2), tape_cells=128)
    with pytest.raises(BudgetExceeded, match="1 invocation"):
        session.prepare_plan(plan, budget=1, **options)
    with pytest.raises(ValueError, match="native tape"):
        session.prepare_plan(plan, budget=1 << 41, **options)
    with pytest.raises(ValueError, match="price limit"):
        priced = GraphSession([(joining, PortExpert(port_library, cost=1 << 62))], ["input"], ["input"])
        priced.prepare_plan(Apply(joining, (leaf, leaf)), budget=1, **options)


def test_graph_registration_reuse_checks_new_plans_and_budget(port_library: Path,
                                                            monkeypatch: pytest.MonkeyPatch) -> None:
    flip = Version("flip", ("input",), "input")
    binding = GraphReplayBinding({flip.manifest.ref: PortExpert(port_library)}, capacity=1, scratch_bytes=2)
    once = Apply(flip, (Given("input", 0),))
    twice = Apply(flip, (once,))
    cases = Packed(b"A", array("q", [1]))
    current = binding.compile(once, (flip,), ("input",), budget=1, cost_budget=1)

    def unexpected_registration(*args: object, **kwargs: object) -> Never:
        raise AssertionError("the unchanged expert catalog was rebuilt")

    with monkeypatch.context() as scoped:
        scoped.setattr(GraphSession, "__init__", unexpected_registration)
        with pytest.raises(BudgetExceeded, match="budget of 1 invocation"):
            binding.compile(twice, (flip,), ("input",), budget=1, cost_budget=2)
        with pytest.raises(BudgetExceeded, match="cost budget"):
            binding.compile(twice, (flip,), ("input",), budget=2, cost_budget=1)
        candidate = binding.compile(twice, (flip,), ("input",), budget=2, cost_budget=2)
        replay = PreparedGraphReplay(current, candidate, steps=1, scratch_bytes=2)
        assert replay.gate(cases, cases, b"\0").accepted
        assert tuple(list(column) for column in replay.outcomes()) == ([0], [1])
        scoped.setenv("NCA_NATIVE", "0")
        with pytest.raises(RuntimeError, match=r"needs the native kernel nca\.native\.graphs"):
            binding.compile(twice, (flip,), ("input",), budget=2, cost_budget=2)

    replacement = Version("flip", ("input",), "input")
    with pytest.raises(ValueError, match="exact expert"):
        binding.compile(once, (replacement,), ("input",), budget=1, cost_budget=1)
