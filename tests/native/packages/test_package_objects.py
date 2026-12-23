"""Package objects that an Elisa program builds and keeps, against the encodings and stores of Python."""

import hashlib
import json
import os
import random
import resource
import signal
import subprocess
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

from nca import native
from nca.abi import Calls, Contract, Manifest
from nca.objects import Attestation, Composite, Constructor, Object, Primitive, Store

TYPES = ("example.question", "example.answer", "example.pair[example.answer,?a]", "?a")
TEXTS = ("", "plain", "a \"quote\" \\ /", "\x00\x1f\x7f\b\f\n\r\t", "øæ 漢字 \U0001f600", "\u2028\ue000\uffff")
NUMBERS = (0, -1, 2**63 - 1, -2**63, 2**63, -2**63 - 1, 10**40, 0.0, -0.0, 1.0, 0.1, 1e16, 1e17, 1e-4, 1e-5, 5e-324, 1.7976931348623157e308)


def encoded(data: Any) -> bytes:
    return json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False).encode()


def reference(encoding: bytes) -> str:
    return "sha256:" + hashlib.sha256(encoding).hexdigest()


@pytest.fixture(scope="module")
def program(tmp_path_factory: pytest.TempPathFactory) -> Path:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    built = tmp_path_factory.mktemp("packages") / "objects"
    subprocess.run([compiler, *native.compile_flags(), "-O2", "-emit", "exe", "-o", built,
                    Path(__file__).with_name("objects.elisa")], check=True, timeout=180)
    return built


def written(folder: Path) -> dict[str, bytes]:
    return {f"sha256:{path.stem}": path.read_bytes() for path in folder.iterdir()}


def value(source: random.Random, depth: int = 0) -> Any:
    kind = source.randrange(5 if depth > 3 else 7)
    if kind < 2:
        return source.choice((*NUMBERS, source.getrandbits(80), source.gauss(0, 1), source.uniform(-1, 1) * 10.0 ** source.randint(-300, 300)))
    if kind < 5:
        return source.choice((*TEXTS, True, False, None))
    items = [value(source, depth + 1) for _ in range(source.randrange(5))]
    return items if kind == 5 else fields(source, depth + 1)


def fields(source: random.Random, depth: int = 0) -> dict[str, Any]:
    return {source.choice(TEXTS) + str(source.randrange(9)): value(source, depth + 1) for _ in range(source.randrange(5))}


def contract(source: random.Random, slotted: bool = True) -> Contract:
    slots = tuple((tuple(source.choices(TYPES, k=source.randrange(1, 4))), source.choice(TYPES)) for _ in range(source.randrange(3) if slotted else 0))
    relevant = tuple(tuple(sorted(source.sample(range(len(inputs)), source.randint(0, len(inputs))))) for inputs, _ in slots[:source.randint(0, len(slots))])
    return Contract(tuple(source.choices(TYPES, k=source.randrange(4))), source.choice(TYPES), slots, relevant)


def effects(source: random.Random) -> frozenset[str] | None:
    return source.choice((None, frozenset(), frozenset(source.sample(("reads", "writes", "ø", "z"), 2))))


def expert(source: random.Random, dependencies: tuple[str, ...]) -> Primitive:
    signature = contract(source)
    counts = tuple(Calls(source.choice((0, 1, 2.5)), source.choice((0.0, 1, 1e-7))) for _ in signature.slots)
    witness = source.choice((None, "example.proof"))
    manifest = Manifest(source.choice(TEXTS) + "expert", source.choice(TEXTS), signature, source.choice((1, 1.0, 0.3)), counts,
                        source.choice((None, counts)), None if dependencies else effects(source), witness, bool(witness) and source.random() < 0.5)
    return Primitive(manifest, source.choice(TEXTS), fields(source), source.choice((None, "sha256:" + "0f" * 32)), source.randrange(2**40),
                     dependencies, source.random() < 0.5)


def filled(seed: int) -> Store:
    source, store = random.Random(seed), Store()
    parts: list[str] = []
    pairs = [store.put(Constructor(source.choice(TEXTS), "1", 2, "a pair"))]
    pairs.append(store.put(Constructor("refined", "1", 2, source.choice(TEXTS), (pairs[0],))))
    for _ in range(source.randint(3, 30)):
        chosen = tuple(source.choices(parts, k=source.randrange(4))) if parts else ()
        turn = source.randrange(4)
        made: Object
        if turn < 2:
            made = expert(source, chosen)
        elif turn == 2:
            uses = Contract((f"{source.choice(pairs)}[?a,example.answer]",), "?a")
            made = Composite(source.choice(TEXTS), "2", chosen, tuple(contract(source).slots), source.choice((None, (), (uses, contract(source, False)))))
        else:
            made = Attestation(source.choice((*parts, *pairs)), source.choice(TEXTS), fields(source), source.choice(TEXTS), source.choice((None, "ab", "")))
        joined = store.put(made)
        if turn < 3:
            parts.append(joined)
    return store


def test_a_program_builds_the_objects_that_python_builds(program: Path, tmp_path: Path) -> None:
    folder = tmp_path / "above" / "store"
    subprocess.run([program, "make", folder], check=True, timeout=20)
    meaning = "a \"pair\"\nø"
    pair = {"kind": "constructor", "name": "pair", "version": "1", "arity": 2, "meaning": meaning, "refines": []}
    ordered = {**pair, "name": "ordered-pair", "refines": [reference(encoded(pair))]}
    slot = [["example.question"], "example.answer"]

    def primitive(name: str, arguments: dict[str, Any], dependencies: list[str]) -> dict[str, Any]:
        signature = {"inputs": ["example.question"], "output": "example.answer", "slots": [slot] if dependencies else [], "relevant": [[0]] if dependencies else []}
        manifest = {"module_id": name, "version": "1", "contract": signature, "cost": 1.5, "calls": [[1, 0.1]] if dependencies else [],
                    "expected_calls": None, "effects": ["reads", "writes"], **({"witness": "example.proof", "witness_queries": True} if dependencies else {})}
        return {"kind": "primitive", "manifest": manifest, "entry": "example:expert", "arguments": arguments, "weights": None, "size": 12,
                **({"dependencies": dependencies, "accounts_inside": True} if dependencies else {})}

    first = primitive("first", {"values": [-2**63, -0.0, 1e-7, None], "æ": True, "name": "tab\t\\"}, [])
    second = primitive("second", {}, [reference(encoded(first))])
    whole = {"kind": "composite", "name": "whole", "version": "2", "members": [reference(encoded(second)), reference(encoded(first))], "requires": [slot],
             "exports": [{"inputs": ["example.question"], "output": "example.answer", "slots": [], "relevant": []}], "effects": None}
    claim = {"kind": "attestation", "subject": reference(encoded(whole)), "claim_kind": "example", "claim": {}, "issuer": "someone"}
    assert written(folder) == {reference(encoded(data)): encoded(data) for data in (pair, ordered, first, second, whole, claim)}
    assert len(Store.open(folder)) == 6


@pytest.mark.parametrize("seed", range(40))
def test_objects_taken_apart_and_written_again_are_the_same(program: Path, tmp_path: Path, seed: int) -> None:
    store = filled(seed)
    store.save(tmp_path / "source")
    told = subprocess.run([program, "rewrite", tmp_path / "source", tmp_path / "target"], check=True, timeout=20, capture_output=True, text=True).stdout
    assert written(tmp_path / "target") == written(tmp_path / "source")
    lines = [line.split() for line in told.splitlines()]
    opened = Store.open(tmp_path / "source")
    assert len(lines) == 3 * len(store)
    for needed, experts, claims in zip(lines[::3], lines[1::3], lines[2::3], strict=True):
        root = needed[-1]
        assert needed[1:] == list(opened.walk(root))
        assert experts[1:] == opened.flatten(root)
        assert claims[1:] == [claim.ref for claim in opened.attestations(root)]


def test_encodings_are_those_of_python(tmp_path: Path) -> None:
    for seed in range(40):
        store = filled(seed)
        store.save(tmp_path / str(seed))
        for name, encoding in written(tmp_path / str(seed)).items():
            data = store.get(name).data()
            assert encoding == encoded(data) and name == reference(encoding)


def corrupt(folder: Path) -> None:
    next(folder.iterdir()).write_bytes(b"{}")


def lacking(folder: Path) -> None:
    pair = next(path for path in folder.iterdir() if b'"name":"pair"' in path.read_bytes())
    pair.unlink()


@pytest.mark.parametrize(("spoil", "status"), [(corrupt, 47), (lacking, 41)])
def test_a_spoiled_folder_is_refused(program: Path, tmp_path: Path, spoil: Callable[[Path], None], status: int) -> None:
    subprocess.run([program, "make", tmp_path / "store"], check=True, timeout=20)
    spoil(tmp_path / "store")
    assert subprocess.run([program, "rewrite", tmp_path / "store", tmp_path / "copy"], timeout=20).returncode == status
    assert not (tmp_path / "copy").exists()


def test_a_file_that_holds_something_else_is_never_replaced(program: Path, tmp_path: Path) -> None:
    subprocess.run([program, "make", tmp_path / "store"], check=True, timeout=20)
    other = tmp_path / "copy" / next((tmp_path / "store").iterdir()).name
    other.parent.mkdir()
    other.write_bytes(b"another's")
    assert subprocess.run([program, "rewrite", tmp_path / "store", tmp_path / "copy"], timeout=20).returncode == 48
    assert other.read_bytes() == b"another's"


def test_a_failed_write_leaves_no_part_of_a_file(program: Path, tmp_path: Path) -> None:
    def limited() -> None:
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (300, 300))

    subprocess.run([program, "make", tmp_path / "store"], check=True, timeout=20)
    limit = subprocess.run([program, "rewrite", tmp_path / "store", tmp_path / "copy"], timeout=20, preexec_fn=limited, stdout=subprocess.DEVNULL)
    assert limit.returncode == 46
    whole, copied = written(tmp_path / "store"), written(tmp_path / "copy")
    assert all(whole.get(name) == encoding for name, encoding in copied.items()) and len(copied) < len(whole)
    subprocess.run([program, "rewrite", tmp_path / "store", tmp_path / "copy"], check=True, timeout=20, stdout=subprocess.DEVNULL)
    assert written(tmp_path / "copy") == whole
