"""Durable finite-evidence non-regression across affected routes."""

from collections.abc import Iterator
from dataclasses import replace
from pathlib import Path
from typing import cast

import pytest

from nca import native
from nca.effects import effect_scope, expert_scope
from nca.evidence import benchmark, evaluation
from nca.memory import MemoryBackend, MemoryRecord, record_store
from nca.objects import Attestation
from nca.retention import baselines, replay_gate


@pytest.fixture
def memory(tmp_path: Path) -> Iterator[tuple[MemoryBackend, tuple[str, ...]]]:
    store = record_store(
        tmp_path / "memory.sqlite", capacity_bytes=10000, read_effect="read", write_effect="write"
    )
    try:
        with effect_scope(frozenset({"read", "write"})), expert_scope(frozenset({"read", "write"})):
            refs = tuple(
                store.append(MemoryRecord("case", str(i).encode(), "source@1", float(i)))
                for i in range(4)
            )
            yield store, refs
    finally:
        store.close()


def retained(identity: str, refs: tuple[str, ...], bits: tuple[bool, ...]) -> Attestation:
    return evaluation(identity, benchmark(refs), bits, "lab", records=refs)


def test_route_losses_cannot_be_offset_by_another_routes_wins(
    memory: tuple[MemoryBackend, tuple[str, ...]],
) -> None:
    store, refs = memory
    claims = (
        retained("old-a", refs[:2], (True, True)),
        retained("old-b", refs[2:], (False, False)),
    )
    result = replay_gate(
        store,
        claims,
        {"lab"},
        lambda identity, record: identity == "old-b" or record.payload == b"0",
        max_cases=4,
    )
    assert not result.accepted
    assert [(r.losses, r.wins, r.accepted) for r in result.routes] == [(1, 0, False), (0, 2, True)]
    permitted = replay_gate(
        store,
        claims,
        {"lab"},
        lambda identity, record: identity == "old-b" or record.payload == b"0",
        max_cases=4,
        max_losses=1,
    )
    assert permitted.accepted


def test_zero_loss_preserves_every_retained_success(
    memory: tuple[MemoryBackend, tuple[str, ...]],
) -> None:
    store, refs = memory
    claims = (retained("old", refs, (True, False, True, False)),)
    result = replay_gate(store, claims, {"lab"}, lambda identity, record: True, max_cases=4)
    assert result.accepted
    assert result.routes[0].losses == 0
    assert result.routes[0].wins == 2


def test_family_is_frozen_before_any_evaluation(
    memory: tuple[MemoryBackend, tuple[str, ...]],
) -> None:
    store, refs = memory
    first = retained("first", refs[:1], (True,))
    second = retained("second", refs[1:2], (True,))

    def evaluate(identity: str, record: MemoryRecord) -> bool:
        if identity == "first":
            assert isinstance(second.claim, dict)
            entries = second.claim["records"]
            assert isinstance(entries, list)
            second.claim["outcomes"] = "0"
            entries[:] = [refs[3]]
            return True
        assert record.payload == b"1"
        return False

    result = replay_gate(store, (first, second), {"lab"}, evaluate, max_cases=2)
    assert not result.accepted
    assert result.routes[1].losses == 1


def test_budget_and_family_errors_happen_before_callbacks(
    memory: tuple[MemoryBackend, tuple[str, ...]],
) -> None:
    store, refs = memory
    claim = retained("route", refs, (True,) * 4)
    calls = []

    def evaluate(identity: str, record: MemoryRecord) -> bool:
        calls.append(identity)
        return True

    for claims, budget in [
        ((claim,), 3),
        ((claim, replace(claim, claim={**claim.claim, "outcomes": "0000"})), 8),
        ((claim, replace(claim, issuer="other")), 8),
    ]:
        with pytest.raises(ValueError):
            replay_gate(store, claims, {"lab"}, evaluate, max_cases=budget)
    assert calls == []


def test_missing_evidence_prevents_result(memory: tuple[MemoryBackend, tuple[str, ...]]) -> None:
    store, _ = memory
    claim = retained("route", ("missing",), (True,))
    with pytest.raises(KeyError):
        replay_gate(store, (claim,), {"lab"}, lambda identity, record: True, max_cases=1)


@pytest.mark.parametrize(
    "mutation",
    [
        {"outcomes": "x"},
        {"outcomes": ""},
        {"records": []},
        {"records": ["same", "same"]},
        {"benchmark": "wrong"},
        {"identity": "another-subject"},
    ],
)
def test_malformed_claim_is_rejected(
    memory: tuple[MemoryBackend, tuple[str, ...]], mutation: dict
) -> None:
    store, refs = memory
    claim = retained("route", refs[:1], (True,))
    broken = replace(claim, claim={**claim.claim, **mutation})
    with pytest.raises(ValueError):
        replay_gate(store, (broken,), {"lab"}, lambda identity, record: True, max_cases=10)


def test_legacy_evaluation_without_memory_binding_is_not_replay_evidence(
    memory: tuple[MemoryBackend, tuple[str, ...]],
) -> None:
    store, refs = memory
    claim = evaluation("route", benchmark(refs), (True,) * 4, "lab")
    with pytest.raises(ValueError):
        replay_gate(store, (claim,), {"lab"}, lambda identity, record: True, max_cases=4)


def test_evaluator_must_return_boolean(memory: tuple[MemoryBackend, tuple[str, ...]]) -> None:
    store, refs = memory
    with pytest.raises(TypeError):
        replay_gate(
            store,
            (retained("route", refs[:1], (True,)),),
            {"lab"},
            lambda identity, record: cast(bool, 1),
            max_cases=1,
        )


def test_signed_baseline_is_verified(memory: tuple[MemoryBackend, tuple[str, ...]]) -> None:
    pytest.importorskip("cryptography")
    from nca.evidence.trust import Ed25519Signer, Trust

    store, refs = memory
    signer = Ed25519Signer()
    claim = signer.sign(retained("route", refs[:1], (True,)))
    trust = Trust({signer.issuer})
    assert replay_gate(store, (claim,), trust, lambda identity, record: True, max_cases=1).accepted
    forged = replace(claim, claim={**claim.claim, "outcomes": "0"})
    with pytest.raises(ValueError, match="trusted"):
        replay_gate(store, (forged,), trust, lambda identity, record: True, max_cases=1)


def test_empty_family_protects_nothing(memory: tuple[MemoryBackend, tuple[str, ...]]) -> None:
    store, _ = memory
    result = replay_gate(store, (), set(), lambda identity, record: False, max_cases=0)
    assert result.accepted and result.routes == ()


@pytest.mark.parametrize("value", [-1, True, 1.5])
def test_invalid_replay_budget(memory: tuple[MemoryBackend, tuple[str, ...]], value: object) -> None:
    store, _ = memory
    with pytest.raises(ValueError):
        replay_gate(store, (), set(), lambda identity, record: True, max_cases=cast(int, value))
    with pytest.raises(ValueError):
        replay_gate(store, (), set(), lambda identity, record: True, max_cases=0, max_losses=cast(int, value))


def test_retained_evaluation_validates_its_binding() -> None:
    for refs, bits, bench in [
        ((), (), benchmark(())),
        (("x", "x"), (True, True), benchmark(("x", "x"))),
        (("x",), (True,), "wrong"),
        (("x",), (1,), benchmark(("x",))),
    ]:
        with pytest.raises(ValueError):
            evaluation("route", bench, cast(tuple[bool, ...], bits), "lab", records=refs)


def test_retained_evaluation_checks_the_outcomes_it_encodes() -> None:
    class ChangingOutcomes(list[bool]):
        def __iter__(self) -> Iterator[bool]:
            first = self.pop()
            self.append(True)
            yield first

    with pytest.raises(ValueError, match="boolean outcomes"):
        evaluation("route", benchmark(("x",)), ChangingOutcomes([cast(bool, 1)]), records=("x",))


def test_single_string_does_not_act_as_substring_issuer_policy(
    memory: tuple[MemoryBackend, tuple[str, ...]],
) -> None:
    store, refs = memory
    with pytest.raises(TypeError):
        replay_gate(
            store,
            (retained("route", refs[:1], (True,)),),
            "laboratory",
            lambda identity, record: True,
            max_cases=1,
        )


def test_retained_binding_survives_artifact_store_round_trip(
    memory: tuple[MemoryBackend, tuple[str, ...]],
    tmp_path: Path,
) -> None:
    from nca.abi import Contract, Manifest
    from nca.objects import Primitive, Store

    episodes, refs = memory
    artifacts = Store()
    identity = artifacts.put(
        Primitive(Manifest("route", "1", Contract(("input",), "output")), "contributor:load")
    )
    claim = retained(identity, refs, (True,) * len(refs))
    artifacts.put(claim)
    directory = tmp_path / "artifacts"
    artifacts.save(directory)
    reopened = Store.open(directory)
    (saved,) = reopened.attestations(identity)
    assert saved.ref == claim.ref
    assert replay_gate(
        episodes, (saved,), {"lab"}, lambda route, record: True, max_cases=len(refs)
    ).accepted


def test_multiple_baselines_union_distinct_cases_per_route(
    memory: tuple[MemoryBackend, tuple[str, ...]],
) -> None:
    store, refs = memory
    first = retained("route", refs[:2], (True, True))
    second = retained("route", refs[1:3], (True, True))
    calls = []

    def evaluate(identity: str, record: MemoryRecord) -> bool:
        calls.append(record.payload)
        return record.payload != b"2"

    result = replay_gate(store, (first, second, first), {"lab"}, evaluate, max_cases=3)
    assert len(result.routes) == 1
    assert result.routes[0].records == refs[:3]
    assert calls == [b"0", b"1", b"2"]
    assert result.routes[0].losses == 1
    assert not result.accepted


@pytest.mark.parametrize("count", [1, 9, 10, 64, 99, 100, 1000])
def test_ordered_native_record_benchmark_matches_canonical_digest(count: int) -> None:
    kernel = native.load("indexed_pages")
    if kernel is None:
        pytest.skip("build indexed_pages for native benchmark validation")
    refs = tuple(f"sha256:{index:064x}" for index in range(count))
    packed = "".join(refs).encode()
    digest = benchmark(refs).encode()
    bits = b"1" * count
    assert kernel.valid_record_evidence(packed, bits, digest)
    assert kernel.valid_text_evidence(refs, bits, digest)
    assert not kernel.valid_record_evidence(packed, bits[:-1] + b"2", digest)
    assert not kernel.valid_record_evidence(packed[:-1], bits, digest)
    assert not kernel.valid_record_evidence(packed, bits[:-1], digest)
    if count > 1:
        assert not kernel.valid_record_evidence(packed[71:] + packed[:71], bits, digest)


@pytest.mark.parametrize("refs", [
    ("",), ("é", "e\u0301", "🧩", "a\x00b"), ("x" * 70, "y" * 72),
    ("x" * 70, "é" * 35 + "a", "y" * 72),
    tuple("å" * width for width in (4, 5, 49, 50, 499, 500)),
])
def test_text_evidence_preserves_utf8_boundaries(refs: tuple[str, ...]) -> None:
    kernel = native.load("indexed_pages")
    if kernel is None:
        pytest.skip("build indexed_pages for native benchmark validation")
    digest = benchmark(refs).encode()
    bits = b"0" * len(refs)
    assert kernel.valid_text_evidence(refs, bits, digest)
    assert not kernel.valid_text_evidence(refs, bits[:-1], digest)
    assert not kernel.valid_text_evidence(refs, bits[:-1] + b"2", digest)
    assert not kernel.valid_text_evidence(refs + ("",), bits, digest)
    assert not kernel.valid_text_evidence(refs, bits, digest[:-1])
    if len(refs) > 1:
        assert not kernel.valid_text_evidence(refs[::-1], bits, digest)


def test_record_evidence_checks_every_reference_byte() -> None:
    kernel = native.load("indexed_pages")
    if kernel is None:
        pytest.skip("build indexed_pages for native benchmark validation")
    refs = ("sha256:" + "0" * 64,)
    digest = benchmark(refs).encode()
    for index, byte in enumerate(digest):
        changed = digest[:index] + bytes([byte ^ 1]) + digest[index + 1:]
        assert not kernel.valid_text_evidence(refs, b"0", changed)
        assert not kernel.valid_record_evidence(refs[0].encode(), b"0", changed)


def test_text_evidence_uses_native_validation_without_coercing_records(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    if native.load("indexed_pages") is None:
        pytest.skip("build indexed_pages for native benchmark validation")
    refs = ("é", "a\x00b")
    digest = benchmark(refs)

    def unexpected_digest(*args: object) -> None:
        pytest.fail("plain text evidence fell back to Python hashing")

    monkeypatch.setattr("nca.evidence.attestations.benchmark", unexpected_digest)
    claim = evaluation("route", digest, (True, False), "lab", records=refs)
    with pytest.raises(ValueError, match="distinct aligned"):
        evaluation("route", digest, (True, False), "lab", records=refs[::-1])
    assert baselines([claim], {"lab"}, max_cases=2) == {"route": dict(zip(refs, "10", strict=True))}
    # The low-level text ABI also accepts UTF-8 bytes, but references must be strings.
    altered = replace(claim, claim={**claim.claim, "records": [refs[0].encode(), refs[1]]})
    with pytest.raises(ValueError, match="invalid retained"):
        baselines([altered], {"lab"}, max_cases=2)


def test_native_evidence_uses_canonical_encoding_for_string_subclasses(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    if native.load("indexed_pages") is None:
        pytest.skip("build indexed_pages for native benchmark validation")

    class Label(str):
        def encode(self, encoding: str = "utf-8", errors: str = "strict") -> bytes:
            return self.upper().encode(encoding, errors)

    refs = (Label("a"), "b")
    digest = benchmark(refs)
    assert digest == benchmark(("A", "b"))

    def unexpected_digest(*args: object) -> None:
        pytest.fail("string subclass triggered a Python digest")

    monkeypatch.setattr("nca.evidence.attestations.benchmark", unexpected_digest)
    claim = evaluation("route", digest, (True, False), records=refs)
    assert baselines([claim], {""}, max_cases=2) == {"route": {"a": "1", "b": "0"}}


def test_baseline_binding_preserves_individual_string_lengths() -> None:
    refs = ("x" * 70, "y" * 72)
    claim = retained("route", refs, (True, False))
    assert baselines([claim], {"lab"}, max_cases=2) == {"route": dict(zip(refs, "10", strict=True))}
    shifted = ("x" * 70 + "y", "y" * 71)
    altered = replace(claim, claim={**claim.claim, "records": list(shifted)})
    with pytest.raises(ValueError, match="invalid retained"):
        baselines([altered], {"lab"}, max_cases=2)


def test_duplicate_keys_fail_even_when_ordered_digest_matches() -> None:
    key = "sha256:" + "0" * 64
    claim = retained("route", (key,), (True,))
    duplicate = replace(claim, claim={**claim.claim, "records": [key, key],
                                      "benchmark": benchmark([key, key]), "outcomes": "11"})
    with pytest.raises(ValueError, match="invalid retained"):
        baselines([duplicate], {"lab"}, max_cases=2)
