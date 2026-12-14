"""Independent byte-level oracle for the native store."""

import struct


def checksum(payload: bytes) -> int:
    """Polynomial long division over GF(2), including 64 trailing zero bits."""
    remainder = int.from_bytes(payload, "big") << 64
    while remainder.bit_length() > 64:
        remainder ^= 0x142F0E1EBA9EA3693 << (remainder.bit_length() - 65)
    return remainder


def descriptor(generation: int, offset: int, data: bytes, version: int = 1) -> bytes:
    prefix = struct.pack("<7sB6Q", b"NCAROOT", version, 42, generation, generation + 10,
                         offset, len(data), checksum(data))
    return prefix + struct.pack("<Q", checksum(prefix))
