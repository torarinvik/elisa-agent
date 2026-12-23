"""What to keep resident and what to fetch ahead: rules change the cost of reads and never the reads (§85)."""
import json
import pickle
import weakref
from collections.abc import Iterable, Sequence
from pathlib import Path
from random import Random

import pytest
from reference.hindsight import hindsight as drawn_in_python

from nca.memory import Access, Codec, Groups, Guarded, ReadTogether, Recent, Store, Use, WorkingMemory, hindsight

JSON = Codec(lambda item: json.dumps(item).encode(), json.loads)


def test_access_preserves_named_log_state() -> None:
    access = Access(3, "notes", 1, "reader", False, True)
    assert weakref.ref(access)() is access
    assert access.__getstate__() == dict(step=3, channel="notes", address=1, reader="reader",
                                        resident=False, wrote=True)
    assert pickle.loads(pickle.dumps(access)) == access


class Contrary:
    """A rule as bad as can be: it moves out what was read last, and fetches whatever it likes."""

    def __init__(self, seed: int) -> None:
        self.random = Random(seed)

    def foretell(self, step: int, keys: Sequence[tuple[str, int]], uses: Sequence[Use]) -> Sequence[float]:
        return [-(step - use.touched) + self.random.random() for use in uses]

    def seen(self, step: int, reads: Sequence[tuple[str, int]]) -> None:
        assert len(set(reads)) == len(reads)

    def after(self, channel: str, address: int) -> Iterable[int]:
        return [self.random.randrange(-3, 80) for _ in range(self.random.randrange(4))]


def paged(path: Path, capacity: int | None = None, **more: object) -> WorkingMemory:
    return WorkingMemory({"seen": capacity, "plain": capacity}, store=Store(path, capacity_bytes=10**6),
                         codecs={"seen": JSON}, resident_bytes=60, log=64, **more)


@pytest.mark.parametrize("capacity", [None, 5])
@pytest.mark.parametrize("rules", [{"keeping": Recent()}, {"keeping": Contrary(1)}, {"ahead": ReadTogether()},
                                   {"keeping": Contrary(2), "ahead": Contrary(3)}])
def test_no_rule_changes_what_is_read(tmp_path: Path, capacity: int | None, rules: dict[str, object]) -> None:
    """read_after_paging (64.10) for any ``Keeping`` and ``Ahead``."""
    memory, random = paged(tmp_path / "m.sqlite", capacity, **rules), Random(0)
    for _ in range(80):
        for channel in ("seen", "plain"):
            memory.write(channel, [memory.step])
        for _ in range(5):
            step, results = random.randrange(memory.step + 1), []
            for channel in ("seen", "plain"):
                try:
                    results.append(memory.at(channel, step))
                except KeyError:
                    results.append(KeyError)
            assert results[0] == results[1]
        memory.advance()
        assert memory.paging.resident_bytes <= 60


def test_the_fixed_rule_moves_out_what_was_read_longest_ago(tmp_path: Path) -> None:
    plain, ruled = paged(tmp_path / "a.sqlite"), paged(tmp_path / "b.sqlite", keeping=Recent())
    random = Random(4)
    for _ in range(300):
        for memory in (plain, ruled):
            memory.write("seen", [memory.step])
        for step in [random.randrange(plain.step + 1) for _ in range(2)]:
            assert plain.at("seen", step) == ruled.at("seen", step)
        for memory in (plain, ruled):
            memory.advance()
    assert plain.paging.misses == ruled.paging.misses > 100


def test_an_old_entry_that_is_still_read_stays_resident_under_a_rule_that_counts_reads(tmp_path: Path) -> None:
    """85.3: the age of an entry and the age of its last read are apart."""

    misses = {}
    for name, keeping in (("recent", Recent()), ("counting", Counting())):
        memory = paged(tmp_path / f"{name}.sqlite", keeping=keeping)
        for step in range(400):
            memory.write("seen", [step])
            if step and step % 40 == 0:
                memory.at("seen", 0)
            memory.advance()
        misses[name] = memory.paging.misses
        used = memory.use("seen", 0)
        assert used is not None and used.reads == 9
    assert misses["counting"] <= 2 < misses["recent"] == 9


class Counting:
    """A rule that keeps what was read often."""

    def foretell(self, step: int, keys: Sequence[tuple[str, int]], uses: Sequence[Use]) -> Sequence[float]:
        return [(step - use.touched) / (1 + use.reads) ** 2 for use in uses]

    def seen(self, step: int, reads: Sequence[tuple[str, int]]) -> None:
        return None


def misses(path: Path, keeping: object, old: bool) -> int:
    """Reading either a few old entries over and over, or what was written a few steps ago."""
    memory, random = paged(path, keeping=keeping), Random(5)
    for step in range(1500):
        memory.write("seen", [step])
        if step > 40:
            memory.at("seen", random.randrange(8) if old and step % 5 == 0 else step - random.randrange(1, 9))
        memory.advance()
    return memory.paging.misses


@pytest.mark.parametrize("old", [True, False])
def test_a_guarded_rule_is_followed_only_where_it_misses_less(tmp_path: Path, old: bool) -> None:
    """85.5, with a rule that is better than the fixed one on one kind of reading and one that is worse."""
    fixed = misses(tmp_path / "fixed.sqlite", None, old)
    for name, rule in (("counting", Counting()), ("contrary", Contrary(6))):
        alone = misses(tmp_path / f"{name}.sqlite", rule, old)
        guard = Guarded(rule, window=100)
        guarded = misses(tmp_path / f"{name}-guarded.sqlite", guard, old)
        assert guarded <= min(alone, fixed) + 40
        assert guard.trusted == (alone < fixed)
    assert (fixed > 200) == old


def test_a_spare_share_of_the_budget_is_freed_so_that_a_rule_is_asked_less(tmp_path: Path) -> None:
    class Counted(Recent):
        asked = 0

        def foretell(self, step: int, keys: Sequence[tuple[str, int]], uses: Sequence[Use]) -> Sequence[float]:
            self.asked += 1
            return super().foretell(step, keys, uses)

    asked = []
    for spare in (0.0, 0.5):
        rule = Counted()
        memory = paged(tmp_path / f"{spare}.sqlite", keeping=rule, spare=spare)
        for step in range(200):
            memory.write("seen", [step])
            memory.advance()
            assert memory.paging.resident_bytes <= 60
        asked.append(rule.asked)
    assert asked[1] * 4 < asked[0]
    with pytest.raises(ValueError):
        paged(tmp_path / "bad.sqlite", spare=1.0)


def test_entries_read_together_are_fetched_together(tmp_path: Path) -> None:
    def run(ahead: ReadTogether | None) -> WorkingMemory:
        memory = paged(tmp_path / f"{ahead is None}.sqlite", ahead=ahead)
        for step in range(200):
            memory.write("seen", [step])
            if step >= 40 and step % 20 == 0:
                assert [memory.at("seen", old)[0] for old in (3, 17, 9)] == [3, 17, 9]
            memory.advance()
        return memory

    alone, together = run(None), run(ReadTogether())
    assert alone.paging.misses == alone.paging.disk_reads == 24
    assert together.paging.misses == together.paging.disk_reads == 6 + 6 and together.paging.fetched_ahead == 12


def test_groups_give_partners_by_share_and_an_item_may_be_in_many() -> None:
    groups: Groups[str] = Groups(share=0.4, least=2)
    for _ in range(4):
        groups.together(["a", "b", "c"])
        groups.together(["a", "d"])
    groups.together(["a", "e"])
    groups.together(["e"])
    assert set(groups.of("a")) == {"b", "c", "d"} == set(groups.of("a"))
    assert set(groups.of("b")) == {"a", "c"} and groups.of("d") == ("a",) and groups.of("e") == () == groups.of("x")
    bounded: Groups[int] = Groups(items=10, least=1, share=0.0)
    for item in range(4000):
        bounded.together([item, item + 1])
    assert [item for item in range(4001) if bounded.of(item)] == list(range(3991, 4001))
    assert len(bounded._labels) <= 1100


def test_hindsight_gives_every_wait_the_log_shows_and_marks_those_it_cuts_short(tmp_path: Path) -> None:
    memory = paged(tmp_path / "m.sqlite")
    for step in range(10):
        memory.write("seen", [step])
        if step in (4, 7):
            memory.at("seen", 1)
        memory.advance()
    assert memory.accesses[0] == Access(0, "seen", 0, None, True, True)
    lessons = [lesson for lesson in hindsight(memory.accesses, memory.step) if lesson.use.written == 1]
    assert [(lesson.use.reads, lesson.since, lesson.wait, lesson.known) for lesson in lessons] == [
        (0, 1, 3, True), (1, 4, 3, True), (2, 7, 3, False)]
    assert lessons[2].use.last == (7, 4)
    others = [lesson for lesson in hindsight(memory.accesses, memory.step) if lesson.use.written != 1]
    assert len(others) == 9 and not any(lesson.known for lesson in others)


@pytest.mark.parametrize("seed", range(40))
def test_hindsight_draws_the_lessons_of_the_reference(seed: int) -> None:
    random, step = Random(seed), 0
    log: list[Access] = []
    for _ in range(random.randrange(120)):
        step += random.randrange(3)
        log.append(Access(step, random.choice("ab"), random.randrange(6), None, False, random.random() < 0.3))
    assert list(hindsight(iter(log), step + 2)) == list(drawn_in_python(log, step + 2))


def test_hindsight_refuses_a_log_that_goes_back_or_beyond_its_end() -> None:
    log = [Access(3, "a", 1, None, False), Access(2, "a", 1, None, False)]
    for given, end in ((log, 5), (log[:1], 2)):
        with pytest.raises(ValueError, match="forward in time"):
            list(hindsight(given, end))


@pytest.mark.parametrize("budget,entries,spare,history", [(7, 4, 0.25, 3), (0, 1, 0.0, 0), (30, 5, 0.0, 100)])
def test_guard_tracks_independent_stores_in_touch_order(tmp_path: Path, budget: int, entries: int,
                                                       spare: float, history: int) -> None:
    guard = Guarded(Counting(), window=4)
    stores = [Store(tmp_path / f"{i}.db", capacity_bytes=100000) for i in range(3)]
    try:
        memories = [WorkingMemory({"x": 9}, store=store, codecs={"x": JSON}, resident_bytes=budget,
                                  resident_entries=entries, log=history, spare=spare, keeping=rule)
                    for store, rule in zip(stores, [Counting(), Recent(), guard], strict=True)]
        expected = [0.0, 0.0]
        for step in range(40):
            for index, memory in enumerate(memories):
                before = memory.paging.misses
                if step % 7 != 6:
                    memory.write("x", "x" * (step % 5))
                    memory.at("x", step)  # A pending page never costs a fetch.
                    for age in (1, 4, 1, 2, 8, 2):
                        address = step - age
                        if address >= 0 and address % 7 != 6:
                            memory.at("x", address)
                    if step % 3 == 2:
                        memory.recent("x", 4)
                memory.advance()
                if index < 2:
                    expected[index] = 0.75 * expected[index] + (memory.paging.misses - before)
            assert guard.misses == pytest.approx(expected)
            assert guard.trusted == (expected[0] < expected[1])
    finally:
        for store in stores:
            store.close()


@pytest.mark.parametrize("window", [0, -1, True, 0.5])
def test_guard_requires_a_positive_step_window(window: int) -> None:
    with pytest.raises(ValueError, match="window"):
        Guarded(Recent(), window=window)


def test_guard_observes_prefetched_pages_without_counting_them_as_reads(tmp_path: Path) -> None:
    class Next:
        def after(self, channel: str, address: int) -> Iterable[int]:
            return (address + 1,)

        def seen(self, step: int, reads: Sequence[tuple[str, int]]) -> None:
            assert reads == (("x", 0), ("x", 1))

    guard = Guarded(Recent())
    store = Store(tmp_path / "ahead.db", capacity_bytes=1000)
    try:
        writer = WorkingMemory({"x": None}, store=store, codecs={"x": JSON})
        for step in range(2):
            writer.write("x", step)
            writer.advance()
        memory = WorkingMemory({"x": None}, store=store, codecs={"x": JSON}, resident_entries=2,
                               ahead=Next(), keeping=guard)
        assert memory.at("x", 0) == 0 and memory.at("x", 1) == 1
        memory.advance()
        assert memory.paging.fetched_ahead == memory.paging.misses == 1
        assert guard.misses == [1.0, 1.0]
    finally:
        store.close()
