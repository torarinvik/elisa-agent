"""Package folders read by Elisa: what it admits and refuses, against the Python reader (THEORY §28)."""

import hashlib
import json
import os
import random
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest
from reference.objects.store import opened

from nca import agents, native
from nca.abi import Calls, Contract, Manifest
from nca.objects import (Attestation, Composite, Constructor, Names, Primitive, Store, canonical,
                         file_digest)
from nca.objects import store as store_module
from nca.packages import expert_library, from_folder, listed

pytestmark = pytest.mark.skipif(native.load("artifacts") is None, reason="the artifacts kernel is not built")

EXAMPLE = Manifest("example.first", "1.0", Contract(("example.value",), "example.byte"), 2.0,
                   effects=frozenset())


def filled() -> Store:
    """A store with every kind of object and every optional field."""
    store = Store()
    value = store.put(Constructor("välue", "1", 1, 'a "value"\n'))
    narrow = store.put(Constructor("narrow", "1", 1, "", (value,)))
    typed = f"{narrow}[seq[{value}[?a]]]"
    reader = store.put(Primitive(
        Manifest("reader", "1", Contract((typed,), "b", (((typed, "?a"), "b"),), ((1,),)), 1e-07,
                 (Calls(1.5, 2),), (Calls(0.1, 0.0),), frozenset({"io", "é"}), "w", True),
        "m:reader", {"a": [1, None, True, {"b": -0.0}]}, "sha256:" + "ab" * 32, 7, (), True))
    asked = store.put(Primitive(Manifest("asked", "1", Contract((), "b"), 3), "m:asked",
                                dependencies=(reader, narrow)))
    package = store.put(Composite("package", "1", (asked, reader), ((("b",), typed),),
                                  (Contract((), "b"),)))
    store.put(Attestation(package, "audit", {"wrong": 0.25}, "scheme:00", "01"))
    store.put(Attestation(package, "audit", {"wrong": 0.5}))
    return store


def keep(folder: Path, encoded: bytes) -> str:
    digest = hashlib.sha256(encoded).hexdigest()
    (folder / f"{digest}.json").write_bytes(encoded)
    return f"sha256:{digest}"


def both_refuse(folder: Path) -> str:
    """Check that both readers refuse, and give the native reader's reason."""
    with pytest.raises((ValueError, KeyError, TypeError)):
        opened(folder)
    with pytest.raises(ValueError) as refusal:
        Store.open(folder)
    cause = refusal.value.__cause__
    assert cause is not None
    return str(getattr(cause, "variant"))


def test_native_store_is_the_reference_store(tmp_path: Path) -> None:
    store = filled()
    store.save(tmp_path)
    (tmp_path / ".nca-left.tmp").write_bytes(b"unfinished")
    found, expected = Store.open(tmp_path), opened(tmp_path)
    assert {reference: found.encoding(reference) for reference in found.references()} == expected._objects
    assert found.references() == list(expected._objects) and len(found) == len(store) == 7
    for reference in found.references():
        assert found.get(reference) == store.get(reference)
        assert found.attestations(reference) == expected.attestations(reference)


def test_absent_and_empty_folders_hold_nothing(tmp_path: Path) -> None:
    assert len(Store.open(tmp_path)) == len(Store.open(tmp_path / "absent")) == 0


def test_changed_files_are_refused(tmp_path: Path) -> None:
    filled().save(tmp_path)
    files = sorted(tmp_path.glob("*.json"))
    first, second = files[0].read_bytes(), files[1].read_bytes()
    for damage in (b"", first[:-1], first + b"\n", first.replace(b"1", b"2", 1), second,
                   json.dumps(json.loads(first), indent=1).encode()):
        files[0].write_bytes(damage)
        assert both_refuse(tmp_path) == "Digest"
    files[0].write_bytes(second)
    files[1].write_bytes(first)
    assert both_refuse(tmp_path) == "Digest"
    files[0].write_bytes(first)
    files[1].write_bytes(second)
    files[0].rename(tmp_path / files[0].name.upper().replace(".JSON", ".json"))
    assert both_refuse(tmp_path) == "Digest"


def test_objects_that_join_wrongly_are_refused(tmp_path: Path) -> None:
    unary = Constructor("unary", "1", 1, "")
    noisy = Primitive(Manifest("noisy", "1", Contract((), "b"), effects=frozenset({"io"})), "m:x")
    quiet = Primitive(Manifest("quiet", "1", Contract((), "b"), effects=frozenset()), "m:x")
    claim = Attestation(noisy.ref, "audit", {})

    def using(*arguments: str) -> Primitive:
        applied = f"{unary.ref}[{','.join(arguments)}]" if arguments else unary.ref
        return Primitive(Manifest("uses", "1", Contract((applied,), "b")), "m:x")

    cases: list[tuple[str, tuple[Any, ...]]] = [
        ("Missing", (Composite("c", "1", (noisy.ref,)),)),
        ("Missing", (using("a"),)),
        ("Missing", (claim,)),
        ("Effects", (noisy, Composite("c", "1", (noisy.ref,), effects=frozenset()))),
        ("Effects", (Composite("open", "1", ()), Composite(
            "c", "1", (Composite("open", "1", ()).ref,), effects=frozenset({"io"})))),
        ("Refused", (noisy, claim, Composite("c", "1", (claim.ref,)))),
        ("Arity", (unary, using("a", "b"))),
        ("Arity", (unary, using())),
        ("Refused", (noisy, Primitive(Manifest("uses", "1", Contract((), f"{noisy.ref}[a]")), "m:x"))),
        ("Arity", (unary, Constructor("binary", "1", 2, "", (unary.ref,)))),
        ("Fields", (quiet, Primitive(quiet.manifest, "m:y", {"dependencies": 1}, None, 0, (quiet.ref,)))),
    ]
    for index, (reason, objects) in enumerate(cases):
        folder = tmp_path / str(index)
        folder.mkdir()
        for item in objects:
            keep(folder, canonical(item.data()))
        assert both_refuse(folder) == reason, index


def test_random_changes_never_admit_what_python_refuses(tmp_path: Path) -> None:
    """Python leaves some fields' types unchecked, so it may admit more, but never the reverse."""
    chosen = random.Random(5)
    encodings = [store.encoding(reference) for store in (filled(),) for reference in store.references()]
    junk: list[Any] = [None, True, 0, -1, 2.0, "", "x", [], {}, ["b", "a"], "sha256:" + "0" * 64, "seq[ a]"]

    def places(value: Any) -> list[tuple[Any, Any]]:
        inner = value.items() if isinstance(value, dict) else enumerate(value) if isinstance(value, list) else ()
        return [found for key, child in list(inner) for found in ((value, key), *places(child))]

    refused = 0
    for index in range(300):
        data = json.loads(chosen.choice(encodings))
        holder, key = chosen.choice(places(data))
        if chosen.random() < 0.3:
            del holder[key]
        elif chosen.random() < 0.3 and isinstance(holder, dict):
            holder[chosen.choice(["extra", "dependencies", "signature", "witness"])] = chosen.choice(junk)
        else:
            holder[key] = chosen.choice(junk)
        folder = tmp_path / str(index)
        folder.mkdir()
        for encoded in encodings:
            keep(folder, encoded)
        keep(folder, canonical(data))
        try:
            found = Store.open(folder).references()
        except ValueError:
            refused += 1
        else:
            assert found == list(opened(folder)._objects)
    assert 100 < refused < 300


@pytest.mark.parametrize("change", [
    lambda text: text.replace('{"', '{ "', 1), lambda text: text.replace("2.0", "2.00"),
    lambda text: text.replace("2.0", "2e0"), lambda text: text.replace("first", "f\\u0069rst"),
    lambda text: text.replace('"size":0', '"size":-0'),
    lambda text: text.replace('"entry":"m:x"', '"entry":"m:x","entry":"m:x"'),
    lambda text: text[:-1], lambda text: "[" * 100_000])
def test_only_the_canonical_spelling_is_an_object(tmp_path: Path, change: Callable[[str], str]) -> None:
    text = canonical(Primitive(EXAMPLE, "m:x").data()).decode()
    changed = change(text)
    assert changed != text
    keep(tmp_path, changed.encode())
    with pytest.raises(ValueError) as refusal:
        Store.open(tmp_path)
    assert getattr(refusal.value.__cause__, "variant") == "NotCanonical"
    with pytest.raises((ValueError, RecursionError)):
        opened(tmp_path)


def written(folder: Path, name: str = "example", blobs: tuple[Path, ...] = (),
            weights: str | None = None, manifest: Manifest = EXAMPLE) -> tuple[str, str]:
    store = Store()
    expert = store.put(Primitive(manifest, "m:x", weights=weights))
    package = store.put(Composite(name, "1", (expert,)))
    agents.write_package_folder(folder, store, [agents.Package(name, None, "1", package)], blobs)
    return package, expert


def test_folders_are_contributions(tmp_path: Path) -> None:
    first, expert = written(tmp_path / "first", "b")
    second, _ = written(tmp_path / "second", "a")
    assert listed(tmp_path / "first", tmp_path / "second") == {
        "a": (tmp_path / "second", second), "b": (tmp_path / "first", first)}
    store = Store()
    assert Names().bind("b", from_folder(tmp_path / "first")(store)) is None
    assert store.flatten(first) == [expert]
    with pytest.raises(LookupError):
        from_folder(tmp_path / "first", "a")(store)
    with pytest.raises(ValueError, match="twice"):
        listed(tmp_path / "first", tmp_path / "first")
    with pytest.raises(OSError):
        listed(tmp_path / "absent")


def test_damaged_lists_are_refused(tmp_path: Path) -> None:
    package, expert = written(tmp_path)
    lock = tmp_path / "agent.lock"
    text = lock.read_text()
    for damage in ("", text[:-3], text.replace("lock\": 1", "lock\": 2"), text.replace('"ref"', '"red"'),
                   text.replace('"packages"', '"packages": [], "packages"')):
        assert damage != text
        lock.write_text(damage)
        with pytest.raises(ValueError, match="list"):
            listed(tmp_path)
    lock.write_text(text.replace(package, "sha256:" + "0" * 64))
    with pytest.raises(ValueError, match="missing"):
        listed(tmp_path)


def test_the_library_must_be_the_one_the_object_describes(tmp_path: Path) -> None:
    compiler, runtime = os.environ.get("ELISA_STAGE1"), os.environ.get("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to build expert libraries")
    library = tmp_path / "described.so"
    native.build_expert(Path(compiler), Path(__file__).parents[1] / "interface" / "described.elisa",
                        Path(runtime), library)
    weights = file_digest(library)
    folder = tmp_path / "package"
    package, expert = written(folder, blobs=(library,), weights=weights)
    found = expert_library(folder, expert)
    assert found == folder / "blobs" / "sha256" / weights.removeprefix("sha256:")
    with pytest.raises(ValueError, match="kind"):
        expert_library(folder, package)
    contract = EXAMPLE.contract
    for index, other in enumerate((
            Manifest("example.other", "1.0", contract, 2.0, effects=frozenset()),
            Manifest("example.first", "1.1", contract, 2.0, effects=frozenset()),
            Manifest("example.first", "1.0", contract, 2.5, effects=frozenset()),
            Manifest("example.first", "1.0", contract, 2.0),
            Manifest("example.first", "1.0", contract, 2.0, effects=frozenset({"io"})),
            Manifest("example.first", "1.0", contract, 2.0, (), (), frozenset()),
            Manifest("example.first", "1.0", contract, 2.0, effects=frozenset(), witness="w"),
            Manifest("example.first", "1.0", Contract(("example.value",) * 2, "example.byte"), 2.0,
                     effects=frozenset()))):
        elsewhere = tmp_path / str(index)
        _, claimed = written(elsewhere, blobs=(library,), weights=weights, manifest=other)
        with pytest.raises(ValueError, match="another expert"):
            expert_library(elsewhere, claimed)
    # Data under its right digest is no library, and a changed library is not opened.
    data = tmp_path / "data"
    data.write_bytes(b"numbers")
    _, plain = written(tmp_path / "plain", blobs=(data,), weights=file_digest(data))
    with pytest.raises(ValueError, match="cannot be opened"):
        expert_library(tmp_path / "plain", plain)
    found.chmod(0o600)
    found.write_bytes(library.read_bytes() + b"\0")
    with pytest.raises(ValueError, match="digest"):
        expert_library(folder, expert)
    found.unlink()
    with pytest.raises(OSError):
        expert_library(folder, expert)


def test_every_native_refusal_has_a_message() -> None:
    kernel = native.load("artifacts")
    assert kernel is not None and set(kernel.PackageError.variants) == set(store_module._REFUSALS)
