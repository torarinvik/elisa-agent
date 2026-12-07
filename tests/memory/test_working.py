"""Working memory: what a channel holds by step, channels read together, and entries pinned and kept (§64)."""
from pathlib import Path

import pytest

from nca.effects import effect_scope, expert_scope
from nca.memory import Entry, MemoryRecord, MemoryStore, WorkingMemory
from nca.thinking import Opinion, think

READ, WRITE = "test.recall", "test.append"
BOUND = 7


def filled(capacity: int, steps: int) -> WorkingMemory:
    """A channel written at every step from nought to ``steps``, now at step ``steps``."""
    memory = WorkingMemory({"seen": capacity})
    memory.write("seen", 0)
    for _ in range(steps):
        memory.advance()
        memory.write("seen", memory.step)
    return memory


def available(memory: WorkingMemory, channel: str, step: int) -> bool:
    try:
        memory.at(channel, step)
    except KeyError:
        return False
    return True


def test_an_entry_is_held_exactly_while_its_age_is_below_the_capacity() -> None:
    """held_iff_age (64.1) and kept_in_time (64.4), over every capacity, step and age up to a bound."""
    for capacity in range(1, BOUND):
        for steps in range(BOUND):
            memory = filled(capacity, steps)
            for age in range(steps + 1):
                assert available(memory, "seen", steps - age) == (age < capacity)
                assert memory.serves("seen", age) == (age < capacity)


def test_a_larger_holding_serves_all_a_smaller_one_does() -> None:
    """held_mono (64.2)."""
    for capacity in range(1, BOUND):
        small, large = filled(capacity, BOUND), filled(capacity + 2, BOUND)
        assert all(available(large, "seen", step) for step in range(BOUND + 1) if available(small, "seen", step))


def test_channels_read_together_are_served_as_far_back_as_the_smaller() -> None:
    """held_together (64.3)."""
    memory = WorkingMemory({"seen": 5, "done": 2})
    for _ in range(BOUND):
        memory.write("seen", ("s", memory.step))
        memory.write("done", ("d", memory.step))
        memory.advance()
    assert memory.together(("seen", "done")) == 2
    both = [step for step in range(memory.step + 1) if available(memory, "seen", step) and available(memory, "done", step)]
    alone = WorkingMemory({"least": 2})
    for _ in range(BOUND):
        alone.write("least", None)
        alone.advance()
    assert both == [step for step in range(alone.step + 1) if available(alone, "least", step)]


def test_a_channel_opened_later_holds_as_one_there_from_the_first_and_leaves_the_others_as_they_were() -> None:
    """64.1: what a channel holds is given by its own capacity and entries."""
    for capacity in range(1, 4):
        memory, alone, first = filled(3, 4), filled(3, 4), WorkingMemory({"own": capacity})
        for _ in range(4):
            first.advance()
        memory.open("own", capacity)
        for _ in range(BOUND):
            for each in (memory, alone):
                each.advance()
                each.write("seen", each.step)
            first.advance()
            for each in (memory, first):
                each.write("own", ("mine", each.step))
            for step in range(memory.step + 1):
                assert available(memory, "seen", step) == available(alone, "seen", step)
                assert available(memory, "own", step) == available(first, "own", step)
        assert memory.back("own", 0) == ("mine", memory.step) and memory.together(("seen", "own")) == min(3, capacity)
    memory = WorkingMemory({"seen": 2})
    with pytest.raises(ValueError):
        memory.open("seen", 3)
    with pytest.raises(ValueError):
        memory.open("own", 0)


def test_what_is_read_back_is_what_was_written() -> None:
    memory = filled(4, 6)
    assert memory.back("seen", 0) == 6
    assert memory.back("seen", 3) == 3
    assert memory.recent("seen", 3) == (Entry(4, 4), Entry(5, 5), Entry(6, 6))
    with pytest.raises(LookupError):
        memory.back("seen", 4)
    with pytest.raises(LookupError):
        memory.recent("seen", 5)


def test_a_step_with_nothing_written_holds_nothing() -> None:
    memory = WorkingMemory({"seen": 3})
    memory.advance()
    assert not available(memory, "seen", 1)
    assert memory.recent("seen", 3) == ()


def test_a_second_entry_at_one_step_and_a_capacity_below_one_are_refused() -> None:
    memory = WorkingMemory({"seen": 2})
    memory.write("seen", "first")
    with pytest.raises(ValueError):
        memory.write("seen", "second")
    with pytest.raises(ValueError):
        WorkingMemory({"seen": 0})


def test_a_pinned_entry_outlives_the_holding_and_an_unkept_one_is_gone() -> None:
    """gone_when_unkept and kept_is_available (64.5)."""
    memory = WorkingMemory({"seen": 2})
    memory.write("seen", "kept")
    memory.pin("seen", 0)
    memory.advance()
    memory.write("seen", "unkept")
    for _ in range(BOUND):
        memory.advance()
    assert memory.at("seen", 0) == "kept"
    assert not available(memory, "seen", 1)
    memory.release("seen", 0)
    assert not available(memory, "seen", 0)
    with pytest.raises(KeyError):
        memory.pin("seen", 1)


def test_an_entry_kept_in_a_store_is_recalled_after_its_channel_let_it_go(tmp_path: Path) -> None:
    store = MemoryStore(tmp_path / "kept.sqlite", capacity_bytes=10000, read_effect=READ, write_effect=WRITE)
    memory = WorkingMemory({"seen": 2})
    memory.write("seen", b"\x01\x02")
    memory.advance()
    with effect_scope(frozenset({READ, WRITE})), expert_scope(frozenset({READ, WRITE})):
        kept = memory.keep("seen", 0, store, lambda entry: MemoryRecord("observation", entry.item, "host@1", float(entry.step)))
        for _ in range(BOUND):
            memory.advance()
        assert not available(memory, "seen", 0)
        assert store.get(kept).payload == b"\x01\x02"
        with pytest.raises(KeyError):
            memory.keep("seen", 0, store, lambda entry: MemoryRecord("observation", entry.item, "host@1", 0.0))
    store.close()


def test_a_note_is_held_until_written_again_dropped_or_as_old_as_its_life() -> None:
    """A note of life ``l`` written at step ``i`` is read at step ``n`` exactly when ``i <= n < i + l`` (76.6)."""
    for life in range(1, BOUND):
        memory = WorkingMemory({"seen": 1})
        memory.scratch.note("thought", "first", life)
        for age in range(BOUND):
            assert ("thought" in memory.scratch) == (age < life)
            if age < life:
                assert memory.scratch.read("thought") == "first" and memory.scratch.age("thought") == age
            memory.advance()
    memory = WorkingMemory({"seen": 1})
    memory.scratch.note("plan", 1)
    for _ in range(BOUND):
        memory.advance()
    assert memory.scratch.read("plan") == 1 and memory.scratch.age("plan") == BOUND
    memory.scratch.note("plan", 2)
    assert memory.scratch.read("plan") == 2 and memory.scratch.age("plan") == 0
    memory.scratch.drop("plan")
    assert "plan" not in memory.scratch
    with pytest.raises(KeyError):
        memory.scratch.read("plan")


def test_a_scratchpad_holds_no_more_notes_than_its_capacity() -> None:
    memory = WorkingMemory({"seen": 1}, notes=2)
    memory.scratch.note("a", 1)
    memory.scratch.note("b", 2, life=1)
    with pytest.raises(MemoryError):
        memory.scratch.note("c", 3)
    memory.scratch.note("a", 4)
    memory.advance()
    memory.scratch.note("c", 3)
    assert memory.scratch.read("a") == 4 and memory.scratch.read("c") == 3 and "b" not in memory.scratch
    with pytest.raises(ValueError):
        memory.scratch.note("d", 0, life=0)
    with pytest.raises(ValueError):
        WorkingMemory({"seen": 1}, notes=0)


class ReadAddress:
    """A concept that reads one address named by the current input."""

    cost = 1.0

    def think(self, memory: WorkingMemory) -> Opinion:
        name = memory.back("query", 0)
        assert isinstance(name, str)
        address = memory.scratch.read(name)
        assert isinstance(address, int)
        return Opinion(chances=(1.0,), hypotheses=(memory.at("stream", address),))


@pytest.mark.parametrize("writes", [1, 257, 16_385])
def test_a_fixed_thinking_step_reads_any_retained_entry_after_the_stream_grows(writes: int) -> None:
    memory = WorkingMemory({"query": 1}, notes=None)
    memory.open("stream", None)
    assert memory.together(("stream",)) is None
    assert memory.together(("stream", "query")) == 1
    for index in range(writes):
        entry = memory.write("stream", f"α {index}")
        memory.scratch.note(f"address {index}", entry.step)
        memory.advance()
    assert memory.back("stream", writes) == "α 0"
    assert memory.recent("stream", 2) == (Entry(writes - 1, f"α {writes - 1}"),)
    assert not memory.serves("stream", -1)
    with pytest.raises(KeyError):
        memory.back("stream", writes + 1)
    for index in {0, writes // 2, writes - 1}:
        memory.write("query", f"address {index}")
        result = think((ReadAddress(),), memory, budget=1.0)
        assert (result.out, result.asked, result.cost) == (f"α {index}", 1, 1.0)
        memory.advance()
        assert not available(memory, "query", memory.step - 1)


def test_replacing_or_dropping_a_timed_note_cancels_its_old_expiry() -> None:
    memory = WorkingMemory({}, notes=None)
    memory.scratch.note("replaced", 1, life=1)
    memory.scratch.note("replaced", 2)
    memory.scratch.note("dropped", 3, life=1)
    memory.scratch.drop("dropped")
    memory.scratch.note("dropped", 4)
    memory.scratch.note("timed", 5, life=1)
    memory.advance()
    assert memory.scratch.read("replaced") == 2
    assert memory.scratch.read("dropped") == 4
    assert "timed" not in memory.scratch
