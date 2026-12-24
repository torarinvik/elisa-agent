"""Evaluation, purity and exactness claims under supplied issuer policies."""
from __future__ import annotations

from collections.abc import Callable, Collection, Sequence
from typing import Any, TypeGuard

from nca.cache import Checks, value_digest
from nca.native import required
from nca.objects import Attestation, Json, Ref, Store
from nca.evidence.trust import Trust, signs


EVALUATION = "evaluation"


Issuers = Collection[str] | Trust


"""Whose evaluations to read: a ``Trust`` of keys whose signatures must
verify (§32), or plain issuer names, which nothing authenticates."""


def trusted(attestation: Attestation, issuers: Issuers) -> bool:
    """Whether an attestation is accepted by the supplied issuer/trust policy."""
    if isinstance(issuers, Trust):
        return issuers.accepts(attestation)
    return _issuer_allowed(attestation.issuer, issuers)


def _issuer_allowed(issuer: str, issuers: Collection[str]) -> bool:
    if isinstance(issuers, (str, bytes)):
        raise TypeError("issuer policy must be a collection of names, not one string")
    return issuer in issuers


def _believed(issuers: Issuers) -> tuple[list[str], bool, Callable[[bytes, bytes, bytes, bytes], bool]]:
    """An issuer policy as the kernel takes it."""
    if isinstance(issuers, (str, bytes)):
        raise TypeError("issuer policy must be a collection of names, not one string")
    signed = isinstance(issuers, Trust)
    return sorted(issuers.issuers if isinstance(issuers, Trust) else issuers), signed, signs


def benchmark(samples: Sequence[Any]) -> Ref:
    """The identity of a benchmark: the digest of its samples, in order."""
    found = value_digest(list(samples))
    if found is None:
        raise ValueError("benchmark samples have no canonical encoding")
    return found


def valid_record_evidence(records: tuple[object, ...], bits: str, expected: object) -> TypeGuard[tuple[str, ...]]:
    """Borrow plain strings and let Elisa frame each key by its UTF-8 byte length."""
    if not records or len(bits) != len(records):
        return False
    if not isinstance(expected, str) or not bits.isascii() or not expected.isascii():
        return False
    kernel = required("indexed_pages")
    if all(type(ref) is str for ref in records):
        return bool(kernel.valid_text_evidence(records, bits.encode("ascii"), expected.encode("ascii")))
    # Match value_digest, including custom encodings on str subclasses.
    encoded = []
    for ref in records:
        if not isinstance(ref, str):
            return False
        encoded.append(ref.encode())
    return bool(kernel.valid_text_evidence(encoded, bits.encode("ascii"), expected.encode("ascii")))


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
    kernel = required("artifacts")
    try:
        found = kernel.claimed_outcomes(store._held, identity, bench, *_believed(issuers))
    except kernel.AttestationError as error:
        raise ValueError(f"trusted evaluations of {identity} on {bench} disagree") from error
    return tuple(map(bool, found["right"])) if found["evaluated"] else None


PURITY = "purity"


def purity(identity: str, checks: Checks, issuer: str = "") -> Attestation:
    """An attestation of the spot checks of ``identity``'s cached outputs
    (§32.3): how many were recomputed and how many did not match."""
    claim = {"identity": identity, "checked": checks.checked, "mismatches": checks.mismatches}
    return Attestation(identity.partition("#")[0], PURITY, claim, issuer)


def refuted(store: Store, identity: str, issuers: Issuers) -> bool:
    """Whether an accepted purity attestation reports a mismatch for
    ``identity``: one mismatch refutes a purity declaration."""
    return required("artifacts").claimed_refuted(store._held, identity, *_believed(issuers))


EXACT = "exact"


def exact(identity: str, reason: str, issuer: str = "") -> Attestation:
    """An attestation that ``identity`` never fails on correct inputs, by
    ``reason`` (a proof or construction), so it is charged rate 0 (§31.5)."""
    return Attestation(identity.partition("#")[0], EXACT,
                       {"identity": identity, "reason": reason}, issuer)


def _attested_exact(store: Store, identity: str, issuers: Issuers) -> bool:
    return required("artifacts").claimed_exact(store._held, identity, *_believed(issuers))
