"""Signed attestations and the keys a deployment trusts (THEORY §32).

An issuer is a public key written ``scheme:key`` (hexadecimal), and a
signature signs the canonical encoding of an attestation's unsigned data.
Schemes are registered by name. Ed25519 signatures are made and checked
natively; where the kernel is not built, both say how to build it. A ``Trust``
accepts an attestation only if its issuer is one of the trusted keys and its
signature verifies under a registered scheme; anything else, including an
unsigned attestation or an unknown scheme, is not accepted.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import replace
from weakref import finalize

from nca.native import required
from nca.objects import Attestation, canonical

Verify = Callable[[bytes, bytes, bytes], bool]
"""``verify(public_key, message, signature)``."""

_SCHEMES: dict[str, Verify] = {}


def register(scheme: str, verify: Verify) -> None:
    """Make signatures of ``scheme`` verifiable."""
    _SCHEMES[scheme] = verify


def verified(attestation: Attestation) -> bool:
    """Whether ``attestation`` is signed by its issuer under a registered scheme."""
    scheme, _, key = attestation.issuer.partition(":")
    verify = _SCHEMES.get(scheme)
    if verify is None or attestation.signature is None:
        return False
    try:
        return verify(bytes.fromhex(key), canonical(attestation.unsigned()),
                      bytes.fromhex(attestation.signature))
    except ValueError:
        return False


def signs(scheme: bytes, key: bytes, message: bytes, signature: bytes) -> bool:
    """Whether a registered scheme says that ``signature`` signs ``message`` under ``key``."""
    verify = _SCHEMES.get(scheme.decode("utf-8", "replace"))
    try:
        return verify is not None and bool(verify(key, message, signature))
    except ValueError:
        return False


class Trust:
    """The issuers whose verified attestations a deployment accepts."""

    def __init__(self, issuers: Iterable[str]) -> None:
        self.issuers = frozenset(issuers)

    def accepts(self, attestation: Attestation) -> bool:
        return attestation.issuer in self.issuers and verified(attestation)


def _verify_ed25519(key: bytes, message: bytes, signature: bytes) -> bool:
    return required("stats").trust_verifies(key, message, signature)


register("ed25519", _verify_ed25519)


class Ed25519Signer:
    """An Ed25519 key pair that signs attestations as issuer ``ed25519:<key>``.

    The key lies in native memory, which ``close`` wipes, or the end of this object where nobody closed it. Python's own
    copies, those of ``private`` and of what ``seed`` gives, cannot be wiped.
    """

    def __init__(self, private: bytes | None = None) -> None:
        self._native = required("stats")
        if private is not None and len(private) != 32:
            raise ValueError("an Ed25519 private key is 32 bytes long")
        self._handle = self._native.signer_draw() if private is None else self._native.signer_open(private)
        self._closing = finalize(self, self._native.signer_close, self._handle)
        public = bytearray(32)
        self._native.signer_key(self._handle, public)
        self.issuer = f"ed25519:{public.hex()}"

    def sign(self, attestation: Attestation) -> Attestation:
        """``attestation`` issued and signed by this key."""
        unsigned = replace(attestation, issuer=self.issuer, signature=None)
        signature = bytearray(64)
        self._native.signer_sign(self._opened(), canonical(unsigned.unsigned()), signature)
        return replace(unsigned, signature=signature.hex())

    def seed(self) -> bytes:
        """The 32 secret bytes that make this signer again. Whoever reads them can sign."""
        seed = bytearray(32)
        self._native.signer_seed(self._opened(), seed)
        return bytes(seed)

    def close(self) -> None:
        """Wipe the key. A closed signer refuses every call, this one too."""
        self._opened()
        self._closing()

    def _opened(self) -> int:
        if not self._closing.alive:
            raise ValueError("the signer is closed")
        return self._handle
