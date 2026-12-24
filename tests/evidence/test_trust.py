"""Signed attestations and trusted evidence (§32)."""

import gc
from dataclasses import replace
from pathlib import Path
from typing import Any

import pytest

from nca import native
from nca.evidence import evaluation, outcomes, promote, trust
from nca.evidence.trust import Ed25519Signer, Trust, verified
from nca.objects import Store
from test_evidence import BENCH, library


def test_signatures_bind_claims_to_keys(tmp_path: Path) -> None:
    store = Store()
    reader = library(store, 1)[0]
    lab = Ed25519Signer()
    claim = lab.sign(evaluation(reader.identity, BENCH, [True, False]))
    assert claim.issuer == lab.issuer and verified(claim)
    assert not verified(replace(claim, claim={**claim.claim, "outcomes": "11"}))
    assert not verified(replace(claim, issuer=Ed25519Signer().issuer))
    assert not verified(replace(claim, signature=None))
    assert not verified(replace(claim, issuer="unknown:00"))
    same = Ed25519Signer(lab.seed())
    assert same.sign(evaluation(reader.identity, BENCH, [True, False])) == claim
    store.put(claim)
    store.save(tmp_path)
    (reopened,) = Store.open(tmp_path).attestations(reader.identity)
    assert reopened == claim and verified(reopened)


def test_only_verified_evaluations_by_trusted_keys_count() -> None:
    store = Store()
    modules = library(store, 2)
    lab, rival = Ed25519Signer(), Ed25519Signer()
    trusted = Trust({lab.issuer})
    good = [i < 20 for i in range(40)]
    store.put(lab.sign(evaluation(modules[0].identity, BENCH, good)))
    store.put(lab.sign(evaluation(modules[1].identity, BENCH, good)))
    # Glowing evidence from an untrusted key, a forgery claiming the lab's
    # key, and an unsigned claim in the lab's name change nothing.
    perfect = [True] * 40
    store.put(rival.sign(evaluation(modules[1].identity, BENCH, perfect)))
    forged = rival.sign(evaluation(modules[1].identity, BENCH, perfect))
    store.put(replace(forged, issuer=lab.issuer))
    store.put(evaluation(modules[1].identity, BENCH, perfect, lab.issuer))
    assert outcomes(store, modules[1].identity, BENCH, trusted) == tuple(good)
    assert promote(modules, store, BENCH, trusted) == (modules, [])
    assert promote(modules, store, BENCH, Trust({rival.issuer}))[1] == []


def test_a_registered_scheme_is_asked_only_about_trusted_keys(monkeypatch: pytest.MonkeyPatch) -> None:
    store = Store()
    reader = library(store, 1)[0]
    asked: list[tuple[bytes, bytes]] = []

    def verify(key: bytes, message: bytes, signature: bytes) -> bool:
        asked.append((key, signature))
        if signature == b"?":
            raise OSError("the key cannot be read")
        return signature == b"!"

    monkeypatch.setitem(trust._SCHEMES, "toy", verify)
    claim = evaluation(reader.identity, BENCH, [True, False], "toy:0a")
    store.put(replace(claim, issuer="toy:0b", signature="21"))
    store.put(replace(claim, claim={**claim.claim, "outcomes": "11"}, signature="22"))
    assert outcomes(store, reader.identity, BENCH, Trust({"toy:0a"})) is None
    assert asked == [(b"\x0a", b'"')]
    store.put(replace(claim, signature="21"))
    assert outcomes(store, reader.identity, BENCH, Trust({"toy:0a"})) == (True, False)
    store.put(replace(claim, signature="3f"))
    with pytest.raises(OSError, match="cannot be read"):
        outcomes(store, reader.identity, BENCH, Trust({"toy:0a"}))


@pytest.mark.parametrize("spelled", ["0x", "é1", 5, ["1"], None])
def test_outcomes_that_are_not_spelled_in_ones_and_noughts_say_nothing(spelled: Any) -> None:
    store = Store()
    reader = library(store, 1)[0]
    claim = evaluation(reader.identity, BENCH, [True], "lab")
    store.put(replace(claim, claim={**claim.claim, "outcomes": spelled}))
    assert outcomes(store, reader.identity, BENCH, {"lab"}) is None
    store.put(claim)
    assert outcomes(store, reader.identity, BENCH, {"lab"}) == (True,)


def test_a_signer_signs_as_rfc_8032_prescribes_until_it_is_closed() -> None:
    # The third test of RFC 8032, section 7.1.
    seed = bytes.fromhex("c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7")
    signer = Ed25519Signer(seed)
    assert signer.issuer == "ed25519:fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025"
    assert signer.seed() == seed
    claim = signer.sign(evaluation("sha256:" + "0" * 64, BENCH, [True]))
    signer.close()
    assert verified(claim)
    for call in (signer.close, signer.seed, lambda: signer.sign(claim)):
        with pytest.raises(ValueError, match="closed"):
            call()
    with pytest.raises(ValueError, match="32 bytes"):
        Ed25519Signer(seed[:-1])


def test_a_forgotten_signer_is_closed_once(monkeypatch: pytest.MonkeyPatch) -> None:
    kernel = native.required("stats")
    close, closed = kernel.signer_close, []

    def counted(handle: int) -> None:
        closed.append(handle)
        close(handle)

    monkeypatch.setattr(kernel, "signer_close", counted)
    forgotten, ended = Ed25519Signer(), Ed25519Signer()
    ended.close()
    assert len(closed) == 1
    del forgotten, ended
    gc.collect()
    assert len(closed) == 2


def test_without_the_kernel_signing_and_checking_say_what_to_build(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NCA_NATIVE", "0")
    with pytest.raises(RuntimeError, match="nca.native"):
        Ed25519Signer()
