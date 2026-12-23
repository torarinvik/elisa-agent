"""The native working memory against its Python reference, and what a store keeps when its writers fail."""
from __future__ import annotations

import json
import os
import random
import signal
import subprocess
import sys
import textwrap
import threading
from array import array
from collections.abc import Callable, Sequence
from pathlib import Path

from groups_reference import GroupsReference
import pytest

from nca import native
from nca.effects import effect_scope, expert_scope
from nca.memory import Codec, Groups, Guarded, IndexedStore, MemoryFull, MemoryRecord, Recent, Store, StoreConflict, Use, WorkingMemory
from nca.memory.working_reference import WorkingMemoryReference

pytestmark = pytest.mark.skipif(native.load("working_memory") is None, reason="needs the working memory's kernel")
JSON = Codec(lambda item: json.dumps(item).encode(), json.loads)


class ByUse:
    """A rule that turns on the use alone, and the reads it was told of."""

    def __init__(self, seed: int) -> None:
        self.seed = seed
        self.told: list[tuple[int, tuple[tuple[str, int], ...]]] = []

    def foretell(self, step: int, keys: Sequence[tuple[str, int]], uses: Sequence[Use]) -> list[float]:
        return [(use.written * 7 + use.reads * 13 + self.seed) % 5 + (step - use.touched) * 0.25 for use in uses]

    def seen(self, step: int, reads: Sequence[tuple[str, int]]) -> None:
        self.told.append((step, tuple(reads)))


class Near(ByUse):
    """Fetches the neighbours of what was missed, some twice and some that never were."""

    def after(self, channel: str, address: int) -> list[int]:
        return [address - 1, address + 1, address + 1, address, address + 4, address - 9]


def answer(call: Callable[[], object]) -> object:
    try:
        return call()
    except (ValueError, LookupError, MemoryError, BufferError, StoreConflict) as error:
        return type(error).__name__, str(error)


def state(memory: WorkingMemory, paged: Sequence[str]) -> object:
    paging = memory.paging
    return (memory.step, paging.resident_bytes, paging.resident_entries, paging.disk_reads, paging.misses,
            paging.fetched_ahead, list(memory.accesses),
            [memory.use(channel, step) for channel in paged for step in range(memory.step + 1)])


def acted(random_: random.Random, names: list[str], paged: list[str], step: int) -> Callable[[WorkingMemory], object]:
    """One call, the same for every memory it is given."""
    name, at, key = random_.choice(names), random_.randint(-2, step + 1), random_.choice([None, b"", b"k", b"q"])
    item = random_.choice(["", 1, "x" * random_.randint(0, 30), [1, 2]])
    steps = array("q")
    payload = b""
    for _ in range(random_.randint(0, 4) * len(paged)):
        data = json.dumps(random_.randint(0, 10 ** random_.randint(0, 9))).encode()
        written = random_.random() < 0.6
        steps.extend((len(data), -1 if key is None else len(key)) if written else (-1, -1))
        payload += data + (key or b"") if written else b""
    points = array("q", (value for _ in range(random_.randint(0, 6))
                         for value in (random_.randrange(max(1, len(paged))), random_.randint(-1, step + 1))))
    room, entries = random_.choice([0, 10, 400]), random_.choice([0, 2, 9])

    def packed(memory: WorkingMemory) -> object:
        rows, output = array("q", [-7] * 18), bytearray(b"!" * room)
        found = answer(lambda: memory.read_encoded_into(points, rows, output, resident_entries=entries))
        return found, rows, output

    calls: list[Callable[[WorkingMemory], object]] = [
        lambda memory: memory.write(name, item, key).step,
        lambda memory: memory.advance(),
        lambda memory: memory.advance(),
        lambda memory: memory.at(name, at),
        lambda memory: memory.at(name, at),
        lambda memory: [(entry.step, entry.item) for entry in memory.recent(name, max(at, 0) % 13)],
        lambda memory: memory.back(name, at % 5),
        lambda memory: memory.newest(name, key or b""),
        lambda memory: memory.pin(name, at),
        lambda memory: memory.release(name, at),
        lambda memory: memory.flush(),
    ]
    if paged:
        calls += [packed, lambda memory: memory.advance_encoded(steps, payload)]
    return random_.choice(calls)


@pytest.mark.parametrize("seed", range(120))
def test_random_runs_agree_with_the_reference(tmp_path: Path, seed: int) -> None:
    random_ = random.Random(seed)
    stored = random_.random() < 0.8
    names = ["a", "b", "ä", "page"][:random_.randint(1, 4)]
    capacities = {name: random_.choice([None, 1, 2, 3, 7]) for name in names}
    paged = [name for name in names if stored and random_.random() < 0.7]
    rule, limit = random_.randrange(5), random_.choice([10**6, 10**6, 300])
    settings = {"resident_bytes": random_.choice([None, 0, 5, 20, 60]), "resident_entries": random_.choice([None, 0, 1, 2, 5]),
                "log": random_.choice([0, 1, 3, 50]), "spare": random_.choice([0.0, 0.3, 0.5])}
    ahead = random_.random() < 0.3
    memories: list[WorkingMemory] = []
    stores: list[Store] = []
    for number, kind in enumerate((WorkingMemory, WorkingMemoryReference)):
        store = Store(tmp_path / str(number), capacity_bytes=limit) if stored else None
        stores += [store] if store is not None else []
        keeping = [None, Recent(), ByUse(seed), Guarded(ByUse(seed), window=3), Guarded(Recent(), ByUse(seed), window=5)][rule]
        memories.append(kind(capacities, store=store, codecs={name: JSON for name in paged} or None, keeping=keeping,
                             ahead=Near(seed) if ahead else None, **settings))
    native_memory, reference = memories
    assert type(native_memory) is WorkingMemory and type(reference) is WorkingMemoryReference
    for _ in range(50):
        call = acted(random_, names, paged, reference.step)
        assert answer(lambda: call(native_memory)) == answer(lambda: call(reference))
        assert state(native_memory, paged) == state(reference, paged)
        for one, other in ((native_memory.keeping, reference.keeping), (native_memory.ahead, reference.ahead)):
            assert getattr(one, "told", None) == getattr(other, "told", None)
            assert getattr(one, "misses", None) == getattr(other, "misses", None)
    for name in paged:
        assert len({tuple(store.read(name, 0)) for store in stores}) == 1
    for store in stores:
        store.close()


@pytest.mark.parametrize("seed", range(20))
def test_groups_agree_with_the_reference(seed: int) -> None:
    random_ = random.Random(seed)
    limits = {"partners": random_.randint(0, 4), "share": random_.choice([0.0, 0.3, 0.5, 1.0]), "least": random_.randint(0, 3),
              "items": random_.choice([0, 3, 10, 10**6]), "together": random_.choice([0, 2, 5, 16])}
    groups: list[Groups[object]] = [Groups(**limits), GroupsReference(**limits)]
    assert [type(counts) for counts in groups] == [Groups, GroupsReference]
    items = [*range(12), *(("page", number) for number in range(random_.choice([5, 3000])))]
    for _ in range(600):
        used = random_.choices(items, k=random_.randint(0, 9))
        for counts in groups:
            counts.together(used)
        assert groups[0].of(used[0] if used else None) == groups[1].of(used[0] if used else None)
    assert [groups[0].of(item) for item in items] == [groups[1].of(item) for item in items]


def test_many_steps_at_once_leave_the_file_that_one_at_a_time_leaves(tmp_path: Path) -> None:
    """What a step may not do shows in the same way however many steps are committed together."""
    random_ = random.Random(3)
    for turn in range(60):
        limits = {"kept": None, "brief": random_.choice([1, 2, 5])}
        capacity = random_.choice([10**6, 60])
        rows = [[random_.choice([None, bytes(random_.randint(0, 9))]) for _ in limits] for _ in range(random_.randint(2, 12))]
        paths = [tmp_path / f"{turn}.{kind}" for kind in ("together", "apart")]
        memories = [WorkingMemory(limits, store=Store(path, capacity_bytes=capacity), codecs=dict.fromkeys(limits, JSON))
                    for path in paths]

        def encoded(steps: Sequence[Sequence[bytes | None]]) -> tuple[array[int], bytes]:
            pages = [page for step in steps for page in step]
            sizes = array("q", (size for page in pages for size in (-1 if page is None else len(page), -1)))
            return sizes, b"".join(page or b"" for page in pages)

        def apart() -> None:
            for row in rows:
                memories[1].advance_encoded(*encoded([row]))

        full = [isinstance(answer(call), tuple) for call in (lambda: memories[0].advance_encoded(*encoded(rows)), apart)]
        assert full[0] == full[1]
        stores = [memory.store for memory in memories]
        assert all(isinstance(store, Store) for store in stores)
        if not full[0]:
            assert stores[0].usage() == stores[1].usage() and stores[0].clock() == stores[1].clock() == len(rows)
            for name in limits:
                assert stores[0].read(name, 0) == stores[1].read(name, 0)
        else:
            assert stores[0].clock() == 0
        for store in stores:
            store.close()


def opened(path: Path, **settings: object) -> WorkingMemory:
    return WorkingMemory({"seen": None}, store=IndexedStore(path), codecs={"seen": JSON}, **settings)


def test_a_write_that_stops_at_any_byte_leaves_the_step_whole_or_absent(tmp_path: Path) -> None:
    """The pages and the directory are appended before one root slot is overwritten, so a crash leaves any part of the
    first with the old root, or any part of the new root."""
    path = tmp_path / "store"
    store = Store(path, capacity_bytes=10**6)
    memory = WorkingMemory({"seen": None}, store=store, codecs={"seen": JSON})
    for step in range(5):
        memory.write("seen", step)
        memory.advance()
    before = path.read_bytes()
    memory.write("seen", "last")
    memory.advance()
    after = path.read_bytes()
    store.close()
    changed = [place for place in range(4096) if before[place] != after[place]]
    slot = changed[0] // 64 * 64
    assert changed[-1] < slot + 64
    appended = [before + after[len(before):end] for end in range(len(before), len(after) + 1, 37)]
    complete = after[:slot] + before[slot:slot + 64] + after[slot + 64:]
    torn = [complete[:slot] + after[slot:slot + size] + complete[slot + size:] for size in range(65)]
    steps = []
    for image in [*appended, *torn]:
        path.write_bytes(image)
        found = opened(path)
        steps.append(found.step)
        assert [found.at("seen", step) for step in range(found.step)] == [0, 1, 2, 3, 4, "last"][:found.step]
        with pytest.raises(KeyError):
            found.at("seen", found.step)
        found.write("seen", "again")
        assert found.advance() == steps[-1] + 1 and opened(path).at("seen", steps[-1]) == "again"
    assert steps[:-1] == [5] * (len(steps) - 1) and steps[-1] == 6


def test_no_damaged_byte_is_read_as_something_else(tmp_path: Path) -> None:
    path = tmp_path / "store"
    memory = WorkingMemory({"seen": None}, store=Store(path, capacity_bytes=10**6), codecs={"seen": JSON})
    for step in range(12):
        memory.write("seen", [step] * 9, key=bytes([step % 3]))
        memory.advance()
    whole = path.read_bytes()
    random_ = random.Random(1)
    refused = 0
    for _ in range(600):
        place = random_.choice([random_.randrange(128), random_.randrange(len(whole))])
        path.write_bytes(whole[:place] + bytes([whole[place] ^ (1 << random_.randrange(8))]) + whole[place + 1:])
        try:
            found = opened(path)
            # The other root may be read where the newest is damaged, which is one step earlier.
            assert found.step in (11, 12)
            assert [found.at("seen", step) for step in range(found.step)] == [[step] * 9 for step in range(found.step)]
        except ValueError:
            refused += 1
    assert refused > 20
    path.write_bytes(whole[:len(whole) // 2])
    with pytest.raises(ValueError):
        opened(path)


def child(code: str, *arguments: object) -> subprocess.Popen[bytes]:
    return subprocess.Popen([sys.executable, "-c", textwrap.dedent(code), *map(str, arguments)], stdout=subprocess.PIPE,
                            env={**os.environ, "PYTHONPATH": os.pathsep.join(sys.path)})


WRITER = """
    import json, sys
    from nca.memory import Codec, IndexedStore, WorkingMemory
    memory = WorkingMemory({"seen": 50}, store=IndexedStore(sys.argv[1]), codecs={"seen": Codec(lambda item: json.dumps(item).encode(), json.loads)})
    while True:
        memory.write("seen", [memory.step] * 40)
        print(memory.advance(), flush=True)
"""


def test_a_killed_writer_loses_no_step_it_told_of(tmp_path: Path) -> None:
    path = tmp_path / "store"
    Store(path, capacity_bytes=10**6).close()
    random_ = random.Random(5)
    for _ in range(6):
        writer = child(WRITER, path)
        assert writer.stdout is not None
        told = 0
        for _ in range(random_.randint(1, 30)):
            told = int(writer.stdout.readline())
        writer.send_signal(signal.SIGKILL)
        told = max([told, *map(int, writer.stdout.read().split())])
        writer.wait()
        memory = opened(path)
        assert memory.step in (told, told + 1)
        assert all(memory.at("seen", step) == [step] * 40 for step in range(max(0, memory.step - 49), memory.step))


def test_a_disk_without_room_ends_no_step(tmp_path: Path) -> None:
    path = tmp_path / "store"
    Store(path, capacity_bytes=10**6).close()
    done = child("""
        import json, resource, signal, sys
        from nca.memory import Codec, IndexedStore, WorkingMemory
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        codec = Codec(lambda item: json.dumps(item).encode(), json.loads)
        memory = WorkingMemory({"seen": None}, store=IndexedStore(sys.argv[1]), codecs={"seen": codec})
        limit = resource.getrlimit(resource.RLIMIT_FSIZE)
        resource.setrlimit(resource.RLIMIT_FSIZE, (40_000, limit[1]))
        while True:
            memory.write("seen", "x" * 5000)
            try:
                memory.advance()
            except OSError:
                break
        step = memory.step
        assert WorkingMemory({"seen": None}, store=IndexedStore(sys.argv[1]), codecs={"seen": codec}).step == step
        assert memory.at("seen", step) == "x" * 5000
        resource.setrlimit(resource.RLIMIT_FSIZE, limit)
        assert memory.advance() == step + 1
        print(step)
    """, path).communicate(timeout=60)[0]
    step = int(done)
    assert step > 1
    memory = opened(path)
    assert memory.step == step + 1 and all(memory.at("seen", past) == "x" * 5000 for past in range(memory.step))


def test_a_memory_goes_on_beside_a_process_that_writes_records(tmp_path: Path) -> None:
    path = tmp_path / "store"
    store = Store(path, capacity_bytes=10**7)
    writer = child("""
        import sys
        from nca.effects import effect_scope, expert_scope
        from nca.memory import MemoryRecord, Store, StoreConflict
        store = Store(sys.argv[1], capacity_bytes=10**7)
        records = store.records(read_effect="read", write_effect="write")
        print("ready", flush=True)
        with effect_scope({"read", "write"}), expert_scope({"read", "write"}):
            for number in range(150):
                while True:
                    try:
                        records.append(MemoryRecord("sha256:" + "a" * 64, str(number).encode(), "beside", number))
                        break
                    except StoreConflict:
                        pass
        print("done", flush=True)
    """, path)
    assert writer.stdout is not None and writer.stdout.readline() == b"ready\n"
    memory = WorkingMemory({"seen": 7}, store=store, codecs={"seen": JSON}, resident_entries=2)
    while writer.poll() is None:
        memory.write("seen", memory.step)
        memory.advance()
        assert memory.at("seen", max(0, memory.step - 6)) == max(0, memory.step - 6)
    assert writer.returncode == 0 and writer.stdout.read() == b"done\n"
    assert memory.step > 5 and store.usage()[0] > 150 * 64
    store.close()


def test_the_slower_of_two_memories_is_refused_and_keeps_its_step_open(tmp_path: Path) -> None:
    path = tmp_path / "store"
    Store(path, capacity_bytes=10**6).close()
    first, second = opened(path), opened(path)
    first.write("seen", "first")
    second.write("seen", "second")
    assert first.advance() == 1
    for _ in range(2):
        with pytest.raises(StoreConflict):
            second.advance()
    assert second.step == 0 and second.at("seen", 0) == "second"
    assert opened(path).at("seen", 0) == "first"


def test_threads_may_share_a_memory(tmp_path: Path) -> None:
    store = Store(tmp_path / "store", capacity_bytes=10**7)
    memory = WorkingMemory({"seen": None}, store=store, codecs={"seen": JSON}, resident_entries=3)
    for step in range(50):
        memory.write("seen", step)
        memory.advance()
    wrong: list[int] = []

    def read(seed: int) -> None:
        random_ = random.Random(seed)
        for step in (random_.randrange(50) for _ in range(300)):
            if memory.at("seen", step) != step:
                wrong.append(step)

    readers = [threading.Thread(target=read, args=(seed,)) for seed in range(4)]
    for reader in readers:
        reader.start()
    for step in range(50, 60):
        memory.write("seen", step)
        memory.advance()
    for reader in readers:
        reader.join()
    assert not wrong and memory.step == 60 and memory.paging.resident_entries == 3
    store.close()
    with pytest.raises(RuntimeError, match="closed"):
        memory.at("seen", 0)


def test_a_store_of_many_entries_is_read_by_the_page(tmp_path: Path) -> None:
    count = 120_000
    store = Store(tmp_path / "store", capacity_bytes=10**9)
    memory = WorkingMemory({"seen": None, "brief": 100}, store=store, codecs={"seen": JSON, "brief": JSON}, resident_bytes=1000)
    for first in range(0, count, 40_000):
        numbers = range(first, first + 40_000)
        sizes = array("q", (size for number in numbers for size in (len(str(number)), 1 if number % 1000 == 0 else -1, 1, -1)))
        memory.advance_encoded(sizes, b"".join(b"%d%s7" % (number, b"k" if number % 1000 == 0 else b"") for number in numbers))
    assert memory.step == count and memory.newest("seen", b"k") == count - 1000
    random_ = random.Random(2)
    for turn in range(2):
        if turn:
            memory = WorkingMemory({"seen": None, "brief": 100}, store=store, codecs={"seen": JSON, "brief": JSON}, resident_bytes=1000)
        assert all(memory.at("seen", step) == step for step in (random_.randrange(count) for _ in range(300)))
        assert memory.paging.resident_bytes <= 1000 and memory.at("brief", count - 99) == 7
        with pytest.raises(KeyError):
            memory.at("brief", count - 100)
        memory.write("seen", "one more")
        assert memory.advance() == (count := count + 1)
    with effect_scope({"read", "write"}), expert_scope({"read", "write"}):
        store.records(read_effect="read", write_effect="write").append(MemoryRecord("sha256:" + "a" * 64, b"beside", "many", 1))
    assert memory.at("seen", count - 1) == "one more"
    store.close()


def test_a_full_store_refuses_the_step_and_takes_a_smaller_one(tmp_path: Path) -> None:
    store = Store(tmp_path / "store", capacity_bytes=12)
    memory = WorkingMemory({"seen": 3}, store=store, codecs={"seen": JSON})
    memory.write("seen", "12345678")
    memory.advance()
    memory.write("seen", "1")
    with pytest.raises(MemoryFull):
        memory.advance()
    assert memory.step == 1 and memory.at("seen", 0) == "12345678" and memory.at("seen", 1) == "1"
    store.close()
