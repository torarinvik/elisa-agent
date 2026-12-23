"""Artifact identity survives caller mutation and serialized admission."""

import pickle
import json
import random
import subprocess
import sys
import time
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from itertools import product
from pathlib import Path
from typing import Any

import pytest

from reference.objects import store as reference_store

from nca.abi import Contract, Manifest
from nca import objects
from nca.objects import Attestation, Constructor, Primitive, Store, canonical


def primitive(arguments: dict | None = None) -> Primitive:
    return Primitive(Manifest("hypothetical", "1", Contract(("source",), "result")),
                     "hypothetical:Expert", arguments or {})


def test_canonical_checks_nested_tuples_and_lists_before_encoding() -> None:
    payload = {"z": [("æ", -0.0)], "a": [{"offset": 1e-12}]}
    assert canonical(payload) == json.dumps(
        payload, sort_keys=True, ensure_ascii=False, separators=(",", ":")
    ).encode()
    for items in (list, tuple):
        with pytest.raises(ValueError, match="string keys"):
            canonical({"nested": items([{1: "value"}])})
        with pytest.raises(ValueError, match="finite numbers"):
            canonical(items([{"values": (float("inf"),)}]))


def test_admitted_bytes_survive_original_and_returned_view_mutation(tmp_path: Path) -> None:
    arguments = {"config": {"values": [1]}}
    obj = primitive(arguments)
    encoded = canonical(obj.data())
    store = Store()
    reference = store.put(obj)
    arguments["config"]["values"].append(2)
    assert obj.ref != reference
    view = store.get(reference)
    assert canonical(view.data()) == encoded and view.ref == reference
    view.arguments["config"]["values"].append(3)
    view.data()["arguments"]["config"]["values"].append(4)
    assert canonical(store.get(reference).data()) == encoded
    store.save(tmp_path)
    assert canonical(Store.open(tmp_path).get(reference).data()) == encoded


def test_attestation_index_returns_independent_views() -> None:
    store = Store()
    subject = store.put(primitive())
    claim = {"observations": [{"value": 1}]}
    note = Attestation(subject, "hypothetical", claim, "issuer")
    encoded = canonical(note.data())
    reference = store.put(note)
    claim["observations"][0]["value"] = 2
    store.attestations(subject)[0].claim["observations"][0]["value"] = 3
    store.get(reference).claim["observations"].append({"value": 4})
    assert len(store.attestations(subject)) == 1
    assert canonical(store.attestations(subject)[0].data()) == encoded


def test_duplicate_admission_and_index_publication_are_serialized() -> None:
    store = Store()
    subject = store.put(primitive())
    note = Attestation(subject, "hypothetical", {"values": [1]}, "issuer")
    with ThreadPoolExecutor(max_workers=8) as pool:
        references = list(pool.map(lambda _: store.put(note), range(64)))
    assert references == [note.ref] * 64
    assert len(store) == 2 and len(store.attestations(subject)) == 1


class CollidingHash:
    def hexdigest(self) -> str:
        return "0" * 64


def test_colliding_admission_cannot_replace_retained_bytes(monkeypatch: pytest.MonkeyPatch) -> None:
    """In the store that the native one is compared with: nobody has two contents of one SHA-256 digest."""
    monkeypatch.setattr(reference_store.hashlib, "sha256", lambda _: CollidingHash())
    store = reference_store.Store()
    first, second = primitive({"value": 1}), primitive({"value": 2})
    reference = store.put(first)
    with pytest.raises(ValueError, match="collision"):
        store.put(second)
    assert store.get(reference).data() == first.data()
    assert len(store) == 1


def test_non_round_trip_metadata_is_refused_before_admission() -> None:
    class ExtraField(Constructor):
        def data(self) -> dict:
            return {**super().data(), "extra": "not part of the object schema"}

    store = Store()
    with pytest.raises(ValueError, match="one too many"):
        store.put(ExtraField("hypothetical", "1", 0, "opaque"))
    assert len(store) == 0


def test_save_refuses_existing_conflicting_contents(tmp_path: Path) -> None:
    store = Store()
    reference = store.put(primitive())
    path = tmp_path / f"{reference.removeprefix('sha256:')}.json"
    path.write_bytes(b"corrupt")
    with pytest.raises(ValueError, match="another content"):
        store.save(tmp_path)
    assert path.read_bytes() == b"corrupt"


def test_failed_writes_never_expose_partial_artifacts(tmp_path: Path) -> None:
    store = Store()
    first = store.put(primitive({"stage": 0}))
    store.save(tmp_path)
    second = store.put(replace(primitive({"stage": 1, "long": "x" * 5000}), dependencies=(first,)))
    script = """
import pickle, resource, signal, sys
from pathlib import Path
store = pickle.load(sys.stdin.buffer)
signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
resource.setrlimit(resource.RLIMIT_FSIZE, (1000, 1000))
try:
    store.save(Path(sys.argv[1]))
except OSError:
    sys.exit(73)
"""
    result = subprocess.run([sys.executable, "-c", script, str(tmp_path)], input=pickle.dumps(store), check=False)
    assert result.returncode == 73
    assert len(Store.open(tmp_path)) == 1
    assert canonical(Store.open(tmp_path).get(first).data()) == canonical(store.get(first).data())
    assert [path.name for path in tmp_path.iterdir()] == [f"{first.removeprefix('sha256:')}.json"]
    store.save(tmp_path)
    assert set(Store.open(tmp_path).references()) == {first, second}


def saving(store: Store, directory: Path) -> "subprocess.Popen[bytes]":
    """Another process that saves the store again and again until it is stopped."""
    script = "import pickle, sys\nfrom pathlib import Path\nstore = pickle.load(sys.stdin.buffer)\nprint(flush=True)\nfor turn in range(10**9): store.save(Path(sys.argv[1]) / str(turn))"
    process = subprocess.Popen([sys.executable, "-c", script, str(directory)], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    assert process.stdin is not None and process.stdout is not None
    process.stdin.write(pickle.dumps(store))
    process.stdin.close()
    assert process.stdout.readline()
    return process


def test_concurrent_saves_publish_identical_complete_files(tmp_path: Path) -> None:
    store = Store()
    for index in range(16):
        store.put(primitive({"index": index, "values": list(range(64))}))
    writers = [saving(store, tmp_path) for _ in range(4)]
    try:
        for turn in range(8):
            store.save(tmp_path / str(turn))
            assert len(Store.open(tmp_path / str(turn))) == len(store)
        assert all(writer.poll() is None for writer in writers)
    finally:
        for writer in writers:
            writer.kill()
            writer.wait()


def test_a_killed_save_leaves_a_readable_store(tmp_path: Path) -> None:
    store = Store()
    first = store.put(primitive())
    for index in range(40):
        store.put(primitive({"index": index, "text": "x" * 3000}))
    for attempt in range(6):
        directory = tmp_path / str(attempt)
        writer = saving(store, directory)
        time.sleep(0.003 * attempt)
        writer.kill()
        writer.wait()
        for folder in directory.glob("*"):
            reopened = Store.open(folder)  # Whatever was being written has a name that is not read.
            assert set(reopened.references()) <= set(store.references())
            store.save(folder)
            assert len(Store.open(folder)) == len(store) and first in Store.open(folder)


def test_all_small_publication_traces_match_complete_non_overwriting_model(tmp_path: Path) -> None:
    """Finite link to publicationRun_retains and publicationRun_source."""
    left, right = Store(), Store()
    names = [f"{store.put(primitive({'side': side})).removeprefix('sha256:')}.json" for side, store in enumerate((left, right))]
    contents = [store.encoding(store.references()[0]) for store in (left, right)]
    # Nothing, one of two stores is saved, or somebody else writes where the first store's file goes.
    for index, trace in enumerate(product((None, 0, 1, "other"), repeat=4)):
        directory = tmp_path / str(index)
        directory.mkdir()
        expected: dict[str, bytes] = {}
        for event in trace:
            if event == "other":
                if names[0] not in expected:
                    (directory / names[0]).write_bytes(b"other")
                    expected[names[0]] = b"other"
            elif event is not None:
                side = int(event)
                store = (left, right)[side]
                if expected.setdefault(names[side], contents[side]) != contents[side]:
                    with pytest.raises(ValueError, match="another content"):
                        store.save(directory)
                else:
                    store.save(directory)
            assert {path.name: path.read_bytes() for path in directory.iterdir()} == expected


def test_pickle_and_legacy_restore_rebuild_validated_snapshots() -> None:
    store = Store()
    reference = store.put(primitive({"values": [1]}))
    reopened = pickle.loads(pickle.dumps(store))
    assert reopened.get(reference).ref == reference
    legacy = Store.__new__(Store)
    legacy.__setstate__({"_objects": {reference: store.get(reference)}, "_about": {}})
    legacy.get(reference).arguments["values"].append(2)
    assert legacy.get(reference).ref == reference
    with pytest.raises(ValueError, match="fresh instance"):
        legacy.__setstate__({"_objects": {}})
    assert legacy.get(reference).ref == reference
    with pytest.raises(ValueError, match="digest"):
        Store.__new__(Store).__setstate__({"_objects": {reference: b"corrupt"}})


def replay_fixture(seed: int, kind: type[Store] | type[reference_store.Store]) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """Generate valid canonical records; schema-invalid cases are tested above."""
    rng = random.Random(seed)
    pool = [primitive({"config": {"values": [index], "text": "éα"}}) for index in range(8)]
    store = kind()
    probes, known = {"missing"}, set()
    hashes, events, rows = {}, [], []
    for step in range(64):
        action = rng.randrange(4)
        status, value = "outside", None
        if action < 2:
            obj = rng.choice(pool)
            if step % 11 == 0:
                obj = replace(obj, dependencies=("sha256:" + "0" * 64,))
            encoded, reference = canonical(obj.data()).decode(), obj.ref
            hashes[encoded] = reference
            probes.add(reference)
            events.append(["put", encoded, not obj.dependencies])
            try:
                result = store.put(obj)
                status = "duplicate" if result in known else "inserted"
                known.add(result)
            except KeyError:
                status = "rejected"
            except ValueError as error:
                assert "collision" in str(error)
                status = "collision"
        elif action == 2:
            reference = rng.choice(sorted(probes))
            events.append(["get", reference])
            try:
                view = store.get(reference)
                assert view.ref == reference
                value, status = canonical(view.data()).decode(), "found"
                # A caller may modify and subsequently resubmit a decoded view.
                view.arguments["config"]["values"].append(step)
                pool.append(view)
            except KeyError:
                status = "missing"
        else:
            events.append(["outside"])
            rng.choice(pool).arguments["config"]["values"].append(step)
        state = {}
        for reference in sorted(known):
            view = store.get(reference)
            assert view.ref == reference
            state[reference] = canonical(view.data()).decode()
        rows.append({"status": status, "value": value, "state": state})
    keys = sorted(probes)
    expected = [{**row, "state": [row["state"].get(key) for key in keys]} for row in rows]
    return {"hashes": list(hashes.items()), "probes": keys, "events": events}, expected


def test_run_retains_and_run_read_identity_match_executable_lean(
        monkeypatch: pytest.MonkeyPatch, lean_replay: Callable[[str, str, Any], Any]) -> None:
    """NCA.Artifacts.run_retains, admitted_read_stable and run_read_identity.

    Canonical object schemas are checked by Python; Lean instantiates its
    universally quantified codec boundary with their UTF-8 encodings. Digest
    tables include real SHA-256 and deliberately colliding digest functions.
    """
    fixtures, expected = [], []
    for collision in (False, True):
        with monkeypatch.context() as scoped:
            if collision:
                scoped.setattr(reference_store.hashlib, "sha256", lambda _: CollidingHash())
                scoped.setattr(objects, "digest", lambda _: "sha256:" + CollidingHash().hexdigest())
            for seed in range(4):
                fixture, result = replay_fixture(seed, reference_store.Store if collision else Store)
                fixtures.append(fixture)
                expected.append(result)
    actual = lean_replay("NCA.Execution.Artifacts", "NCA/Execution/ArtifactReplay.lean", fixtures)
    assert len(actual) == len(expected)
    for fixture, (observed, wanted) in enumerate(zip(actual, expected, strict=True)):
        assert len(observed) == len(wanted)
        for step, (row, target) in enumerate(zip(observed, wanted, strict=True)):
            assert row == target, f"artifact replay fixture {fixture}, step {step}"


def test_iterative_traversal_matches_ordered_dag_reference() -> None:
    from nca.objects import Composite

    # All ordered five-node DAGs, with duplicate edges and mixed primitive /
    # composite nodes. Primitive dependencies belong to walk, never flatten.
    edges = [(a, b) for a in range(5) for b in range(a)]
    for mask in range(1 << len(edges)):
        store = Store()
        refs = []
        children: dict[str, tuple[str, ...]] = {}
        transparent: dict[str, bool] = {}
        for a in range(5):
            members = tuple(refs[b] for bit, (parent, b) in enumerate(edges)
                            if parent == a and mask & (1 << bit))
            members = (*reversed(members), *members[:1])
            is_composite = a > 0 and a % 2 == 0
            obj = (Composite(f"node-{a}", "1", members) if is_composite else
                   replace(primitive({"node": a}), dependencies=members))
            ref = store.put(obj)
            refs.append(ref)
            children[ref], transparent[ref] = members, is_composite

        def reference(node: str, flatten: bool, seen: set[str], output: list[str]) -> None:
            if node in seen:
                return
            if not flatten or not transparent[node]:
                seen.add(node)
            if not flatten or transparent[node]:
                for child in children[node]:
                    reference(child, flatten, seen, output)
            if not flatten or not transparent[node]:
                output.append(node)

        for flatten in (False, True):
            expected: list[str] = []
            reference(refs[-1], flatten, set(), expected)
            actual = store.flatten(refs[-1]) if flatten else list(store.walk(refs[-1]))
            assert actual == expected
            if not flatten:
                emitted: set[str] = set()
                for parent in actual:
                    assert set(children[parent]) <= emitted  # dependency_append_order
                    assert parent not in emitted
                    emitted.add(parent)


def test_deep_and_shared_composites_do_not_use_the_python_call_stack() -> None:
    import sys
    from nca.objects import Composite

    store = Store()
    first = store.put(primitive())
    reference = first
    depth = sys.getrecursionlimit() + 50
    for i in range(depth):
        reference = store.put(Composite(f"level-{i}", "1", (reference, reference)))
    order = list(store.walk(reference))
    assert len(order) == depth + 1 and order[0] == first and order[-1] == reference
    assert store.flatten(reference) == [first]


@pytest.mark.parametrize("exported", [False, True])
def test_deep_installation_is_lazy_and_does_not_recurse(exported: bool) -> None:
    import sys
    from nca.loader import ExpertStore, LazyExpert
    from nca.objects import Composite
    from nca.packages import Export, install

    store = Store()
    leaf = primitive()
    ref = store.put(leaf)
    depth = sys.getrecursionlimit() + 50
    for level in range(depth):
        ref = store.put(Composite(f"scope-{level}", "1", (ref,),
                                  exports=(leaf.manifest.contract,) if exported else None))
    residents = ExpertStore(budget=0)
    scope = install(store, ref, experts=residents)
    assert len(scope) == 1 and scope[0].manifest.contract == leaf.manifest.contract
    expert = scope[0]
    count = 0
    while isinstance(expert, Export):
        assert len(expert.members) == 1
        expert = expert.members[0]
        count += 1
    assert count == (depth if exported else 0)
    assert isinstance(expert, LazyExpert) and residents.stats.loads == 0
    assert residents.resident_bytes == 0


def test_scope_continuations_preserve_occurrences_sharing_and_empty_results() -> None:
    from nca.loader import ExpertStore
    from nca.objects import Composite
    from nca.packages import Export, install_scopes

    store = Store()
    leaf = primitive()
    ref = store.put(leaf)
    empty = store.put(Composite("empty", "1", ()))
    exported = store.put(Composite("exported", "1", (empty, ref),
                                   exports=(leaf.manifest.contract,)))
    root = store.put(Composite("root", "1", (empty, exported, exported, ref, ref)))
    residents = ExpertStore()
    roots = install_scopes(store, (root, empty, exported, ref), experts=residents)
    first, second, direct = roots[0]
    assert isinstance(first, Export) and isinstance(second, Export)
    assert first is not second and first is not roots[2][0]
    assert first.identity == second.identity == roots[2][0].identity
    assert first.members[0] is second.members[0] is roots[2][0].members[0] is direct is roots[3][0]
    assert roots[1] == [] and residents.stats.loads == 0
    dependent = store.put(replace(leaf, dependencies=(empty, empty)))
    scoped = install_scopes(store, (dependent, empty), experts=residents)
    assert scoped[1] == [] and scoped[0][0].dependencies == ()


def test_continuation_installation_matches_recursive_scope_graphs() -> None:
    import runpy
    from nca.abi import Module
    from nca.objects import Composite
    from nca.packages import Export, install_scopes

    reference = runpy.run_path(str(Path(__file__).parents[2] / "benchmarks" / "artifact_store.py"))[
        "recursive_install_scopes"]

    def signature(scopes: tuple[list[Module], ...]) -> tuple[Any, ...]:
        ids: dict[int, int] = {}
        pending: list[Module] = []

        def intern(module: Module) -> int:
            if id(module) not in ids:
                ids[id(module)] = len(pending)
                pending.append(module)
            return ids[id(module)]

        roots = tuple(tuple(intern(module) for module in scope) for scope in scopes)
        nodes = []
        cursor = 0
        while cursor < len(pending):
            module = pending[cursor]
            children = module.members if isinstance(module, Export) else getattr(module, "dependencies", ())
            nodes.append((type(module), module.identity, module.manifest,
                          getattr(module, "cache_identity", None),
                          tuple(intern(child) for child in children)))
            cursor += 1
        return roots, tuple(nodes)

    edges = [(a, b) for a in range(2, 5) for b in range(a)]
    for mask in range(1 << len(edges)):
        store = Store()
        refs = [store.put(primitive({"node": a})) for a in range(2)]
        for a in range(2, 5):
            members = (refs[0], *(refs[b] for bit, (parent, b) in reversed(tuple(enumerate(edges)))
                                  if parent == a and mask & (1 << bit)))
            obj = (replace(primitive({"node": a}), dependencies=members) if a == 3 else
                   Composite(f"scope-{a}", "1", members,
                             exports=(primitive().manifest.contract,) if a == 2 else None))
            refs.append(store.put(obj))
        roots = (refs[-1], refs[2], refs[0], refs[-1])
        assert signature(install_scopes(store, roots)) == signature(reference(store, roots))
