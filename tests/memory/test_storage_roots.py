"""Check native recovery against independently encoded, immutable store images."""

import os
import struct
import subprocess
from pathlib import Path

import pytest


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


def test_native_root_recovery(tmp_path: Path) -> None:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler or not os.getenv("ELISA_RUNTIME_OBJ"):
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ for native recovery tests")
    program = tmp_path / "inspect"
    source = Path(__file__).parents[1] / "native/storage_roots.elisa"
    subprocess.run([compiler, "-Wnever-leak=strict", "-emit", "exe", "-o", program, source],
                   check=True, timeout=25)
    subprocess.run([program], check=True, timeout=5)
    path = tmp_path / "store"
    older = b"123456789"
    newer = bytes(range(256)) * 33 + b"tail"
    even = descriptor(2, 8192, older)
    odd = descriptor(3, 8192 + len(older), newer)

    def inspect(first: bytes, second: bytes, data: bytes, expected: int) -> None:
        image = first.ljust(4096, b"\0") + second.ljust(4096, b"\0") + data
        path.write_bytes(image)
        assert subprocess.run([program, path], timeout=5).returncode == expected
        assert path.read_bytes() == image

    inspect(even, odd, older + newer + b"unpublished", 3)
    inspect(even, odd[:37], older + newer, 2)
    inspect(even, b"", older, 2)
    inspect(b"", b"", older, 100)
    inspect(even, odd, older + newer[:-1], 100)
    inspect(even, odd, older + newer[:-1] + b"!", 100)
    inspect(even, descriptor(3, 8201, newer, version=2), older + newer, 101)
    inspect(descriptor(4, 8192, older), odd, older + newer, 4)
    inspect(descriptor(4, 2**63, older), odd, older + newer, 100)

    # A high logical offset must not wrap to the valid-looking data at 8192.
    offset = (1 << 32) + 8192
    with path.open("wb") as stream:
        stream.write(descriptor(2, offset, older))
        stream.seek(8192)
        stream.write(b"wrongpage")
        stream.seek(offset)
        stream.write(older)
    assert subprocess.run([program, path], timeout=5).returncode == 2
