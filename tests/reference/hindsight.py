"""The lessons of a log of accesses as they were drawn in Python, to compare the kernel's with."""
from collections.abc import Iterable, Iterator

from nca.memory import Access, Use
from nca.memory.keeping import Lesson


def hindsight(accesses: Iterable[Access], end: int) -> Iterator[Lesson]:
    """The lessons of a log that ends at step ``end`` (§85.2), one for each stretch between an entry's writing or
    reading and its next reading. Entries the log does not show written are taken up at their first read."""
    uses: dict[tuple[str, int], Use] = {}
    for access in accesses:
        key = access.channel, access.address
        use = uses.get(key)
        if access.wrote or use is None:
            uses[key] = Use(access.address) if access.wrote else Use(access.address).read(access.step)
            continue
        yield Lesson(use, use.touched, access.step - use.touched, True)
        uses[key] = use.read(access.step)
    for use in uses.values():
        yield Lesson(use, use.touched, end - use.touched, False)
