"""Evaluation, purity and exactness claims under supplied issuer policies."""
from __future__ import annotations

from collections.abc import Collection, Sequence
from typing import Any, TypeGuard

from nca.cache import Checks, value_digest
from nca.native import load
from nca.objects import Attestation, Json, Ref, Store
from nca.evidence.trust import Trust


EVALUATION = "evaluation"


Issuers = Collection[str] | Trust


"""Whose evaluations to read: a ``Trust`` of keys whose signatures must
verify (§32), or plain issuer names, which nothing authenticates."""


def trusted(attestation: Attestation, issuers: Issuers) -> bool:
    """Whether an attestation is accepted by the supplied issuer/trust policy."""
    if isinstance(issuers, Trust):
        return issuers.accepts(attestation)
    if isinstance(issuers, (str, bytes)):
        raise TypeError("issuer policy must be a collection of names, not one string")
    return attestation.issuer in issuers


def benchmark(samples: Sequence[Any]) -> Ref:
    """The identity of a benchmark: the digest of its samples, in order."""
    found = value_digest(list(samples))
    if found is None:
        raise ValueError("benchmark samples have no canonical encoding")
    return found


def _packed_keys(records: tuple[object, ...]) -> TypeGuard[tuple[str, ...]]:
    return all(type(ref) is str and len(ref) == 71 and ref.isascii() for ref in records)


def valid_record_evidence(records: tuple[object, ...], bits: str, expected: object) -> TypeGuard[tuple[str, ...]]:
    """Use the packed digest only when each string has the canonical byte width."""
    if not records or len(bits) != len(records):
        return False
    if not isinstance(expected, str) or not bits.isascii() or not expected.isascii():
        return False
    kernel = load("indexed_pages")
    if kernel is not None:
        if _packed_keys(records):
            return bool(kernel.valid_record_evidence(
                "".join(records).encode("ascii"), bits.encode("ascii"), expected.encode("ascii")))
        if all(type(ref) is str for ref in records):
            return bool(kernel.valid_text_evidence(records, bits.encode("ascii"), expected.encode("ascii")))
        # Match value_digest, including custom encodings on str subclasses.
        encoded = []
        for ref in records:
            if not isinstance(ref, str):
                return False
            encoded.append(ref.encode())
        return bool(kernel.valid_text_evidence(encoded, bits.encode("ascii"), expected.encode("ascii")))
    return (all(isinstance(ref, str) for ref in records)
            and all(bit in "01" for bit in bits) and benchmark(records) == expected)


def evaluation(identity: str, bench: Ref, outcomes: Sequence[bool],
               issuer: str = "", *, records: Sequence[Ref] | None = None) -> Attestation:
    """An attestation that the expert ``identity`` was right (``True``) or
    wrong on each sample of ``bench``. Its subject is the stored object the
    identity names: the expert, or the composite an export belongs to.
    Optional ``records`` bind an ordered durable-memory benchmark; payload
    interpretation and truthful correctness remain the issuer's claim."""
    subject = identity.partition("#")[0]
    claim: dict[str, Json] = {"identity": identity, "benchmark": bench}
    if records is None:
        claim["outcomes"] = "".join("1" if o else "0" for o in outcomes)
    else:
        records = tuple(records)
        encoded = []
        for outcome in outcomes:
            if type(outcome) is not bool:
                raise ValueError("retained evaluation needs boolean outcomes")
            encoded.append("1" if outcome else "0")
        bits = "".join(encoded)
        if not valid_record_evidence(records, bits, bench) or len(set(records)) != len(records):
            raise ValueError("retained evaluation needs distinct aligned benchmark records")
        claim["outcomes"] = bits
        claim["records"] = list(records)
    return Attestation(subject, EVALUATION, claim, issuer)


def outcomes(store: Store, identity: str, bench: Ref,
             issuers: Issuers) -> tuple[bool, ...] | None:
    """The outcomes of ``identity`` on ``bench`` that ``issuers`` attest, or
    ``None`` if none do; trusted evaluations that disagree are an error."""
    found = {a.claim["outcomes"] for a in store.attestations(identity.partition("#")[0], EVALUATION)
             if trusted(a, issuers) and a.claim.get("identity") == identity
             and a.claim.get("benchmark") == bench}
    if len(found) > 1:
        raise ValueError(f"trusted evaluations of {identity} on {bench} disagree")
    return tuple(c == "1" for c in found.pop()) if found else None


PURITY = "purity"


def purity(identity: str, checks: Checks, issuer: str = "") -> Attestation:
    """An attestation of the spot checks of ``identity``'s cached outputs
    (§32.3): how many were recomputed and how many did not match."""
    claim = {"identity": identity, "checked": checks.checked, "mismatches": checks.mismatches}
    return Attestation(identity.partition("#")[0], PURITY, claim, issuer)


def refuted(store: Store, identity: str, issuers: Issuers) -> bool:
    """Whether an accepted purity attestation reports a mismatch for
    ``identity``: one mismatch refutes a purity declaration."""
    return any(trusted(a, issuers) and a.claim.get("identity") == identity
               and a.claim.get("mismatches", 0) > 0
               for a in store.attestations(identity.partition("#")[0], PURITY))


EXACT = "exact"


def exact(identity: str, reason: str, issuer: str = "") -> Attestation:
    """An attestation that ``identity`` never fails on correct inputs, by
    ``reason`` (a proof or construction), so it is charged rate 0 (§31.5)."""
    return Attestation(identity.partition("#")[0], EXACT,
                       {"identity": identity, "reason": reason}, issuer)


def _attested_exact(store: Store, identity: str, issuers: Issuers) -> bool:
    return any(trusted(a, issuers) and a.claim.get("identity") == identity
               for a in store.attestations(identity.partition("#")[0], EXACT))
