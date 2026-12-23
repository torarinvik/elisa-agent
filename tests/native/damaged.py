"""What opening a saved learner makes of bytes that are not those that were saved."""

import hashlib
import random
from collections.abc import Callable


def sealed(body: bytes) -> bytes:
    return body + hashlib.sha256(body).digest()


def refused_when_damaged(image: bytes, resumed: Callable[[bytes], object], refusal: type[Exception], times: int) -> int:
    """Check that bytes are refused once any changed. With numbers that somebody else wrote, under the right digest,
    a learner is refused or opened, and opening it is never a fault. Gives how many of ``times`` such were refused."""
    def refused(damaged: bytes) -> bool:
        try:
            resumed(damaged)
        except refusal:
            return True
        return False

    source, body = random.Random(len(image)), image[:-32]
    assert not refused(image) and sealed(body) == image
    assert all(map(refused, (b"", body, image[:-1], image + b"\0", bytes([image[0] ^ 1]) + image[1:], image[:-1] + bytes([image[-1] ^ 1]))))
    assert all(refused(sealed(body[:cut])) for cut in range(0, len(body), 97)) and refused(sealed(body + bytes(8)))
    count = 0
    for _ in range(times):
        at, number = 8 * source.randrange(len(body) // 8), source.choice((-1, 0, 1, 2, 7, 1 << 31, 1 << 62, -1 << 63))
        count += refused(sealed(body[:at] + number.to_bytes(8, "little", signed=True) + body[at + 8:]))
    return count
