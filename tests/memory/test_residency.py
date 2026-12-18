"""Residency replay against the store's durable paging and edge cases."""

from array import array
from collections.abc import Iterator
from pathlib import Path
from random import Random
from types import ModuleType

import pytest

from nca import native
from nca.memory import Access, Codec, ResidencyReplay, ResidencyReport, ResidencyTrace, Store, WorkingMemory, replay_points


@pytest.fixture
def residency() -> ModuleType:
    kernel = native.load("residency")
    if kernel is None:
        pytest.skip("native residency kernel unavailable or disabled")
    return kernel


def test_trace_width_covers_both_read_and_write_codes() -> None:
    from nca.memory.replay import _code_width

    assert _code_width(2**31) == ("i" if array("i").itemsize == 4 else "q")
    assert _code_width(2**31 + 1) == "q"


def test_labeled_trace_preserves_read_and_write_extremes(residency: ModuleType) -> None:
    from nca.memory.replay import _encode

    for count, width in ((2**31, 4), (2**31 + 1, 8)):
        code = count - 1
        accesses = [Access(0, "a", 0, None, False, wrote) for wrote in (True, False)]
        trace = _encode(residency, {"a": {0: code}}, count, iter(accesses))
        assert trace.itemsize == (width if array("i").itemsize == 4 else 8)
        assert list(trace) == [~code, code]


def test_compact_replay_matches_wide_and_rejects_invalid_tail(residency: ModuleType) -> None:
    replay = ResidencyReplay({("a", 0): 0, ("b", 9): 7}, [7, 0, 7], resident_entries=1)
    tokens = [~0, 0, ~1, 0, 1, 1]
    expected = replay.run_encoded(array("q", tokens))
    assert replay.run_encoded(memoryview(array("i", tokens))) == expected
    # Unsigned values are numeric page codes, never reinterpreted as writes.
    with pytest.raises(residency.ResidencyError):
        replay.run_encoded(array("I", [2**32 - 1]))
    for invalid in (-2**31, 2**31 - 1, 2, ~2):
        misses = array("q", [-1, -1])
        with pytest.raises(residency.ResidencyError):
            residency.replay_compact(array("q", [0, 7]), array("i", [*tokens, invalid]),
                                     array("q", [0, 7]), misses)
        assert list(misses) == [-1, -1]


@pytest.mark.parametrize("length", [0, 1, 63, 64, 65, 128, 257])
def test_label_stream_is_consumed_once_across_buffer_growth(residency: ModuleType, length: int) -> None:
    from nca.memory.replay import _encode

    def stream() -> Iterator[Access]:
        for index in range(length):
            yield Access(index, "a", index % 3, None, False, wrote=index % 2 == 0)

    expected = [~(i % 3) if i % 2 == 0 else i % 3 for i in range(length)]
    assert _encode(residency, {"a": {i: i for i in range(3)}}, 3, stream()).tolist() == expected


def test_labeled_iterator_error_is_not_an_end_of_log(residency: ModuleType) -> None:
    def broken() -> Iterator[Access]:
        for index in range(70):
            yield Access(index, "a", 0, None, False)
        raise RuntimeError("interrupted log")

    replay = ResidencyReplay({("a", 0): 3}, [1])
    with pytest.raises(RuntimeError, match="interrupted log"):
        replay.run(broken())
    assert replay.run([Access(0, "a", 0, None, False)]) == ResidencyReport(1, (1,))


def test_labeled_stream_stops_at_first_unknown_page(residency: ModuleType) -> None:
    def missing() -> Iterator[Access]:
        yield Access(0, "a", 1, None, False)
        raise AssertionError("read past unknown page")

    with pytest.raises(KeyError) as error:
        ResidencyTrace({("a", 0): 3}, missing())
    assert error.value.args == (("a", 1),)


@pytest.mark.parametrize("count", [1, 2**31 + 1])
@pytest.mark.parametrize("channel", ["known", "unknown"])
def test_missing_page_reports_the_original_labels(residency: ModuleType, count: int, channel: str) -> None:
    from nca.memory.replay import _encode

    reads: list[str] = []

    class ChangingAccess(Access):
        def __getattribute__(self, name: str) -> object:
            if name in ("channel", "address"):
                if name in reads:
                    pytest.fail(f"read {name} again after lookup failed")
                reads.append(name)
            return super().__getattribute__(name)

    access = ChangingAccess(0, channel, 1, None, False)
    with pytest.raises(KeyError) as error:
        _encode(residency, {"known": {0: 0}}, count, [access])
    assert error.value.args == ((channel, 1),)
    assert reads == ["channel", "address"]


def test_channel_hash_error_precedes_address_lookup(residency: ModuleType) -> None:
    from nca.memory.replay import _encode

    class BrokenChannel(str):
        def __hash__(self) -> int:
            raise LookupError("channel hash")

    class UnreadableAddress(Access):
        def __getattribute__(self, name: str) -> object:
            if name == "address":
                raise AssertionError("unexpected address lookup")
            return super().__getattribute__(name)

    access = UnreadableAddress(0, BrokenChannel("known"), 1, None, False)
    with pytest.raises(LookupError, match="channel hash"):
        _encode(residency, {"known": {1: 0}}, 1, [access])


def test_label_lookup_holds_directory_across_address_callback(residency: ModuleType) -> None:
    from nca.memory.replay import _encode

    pages = {"known": {1: 0}}

    class ClearingAccess(Access):
        def __getattribute__(self, name: str) -> object:
            if name == "address":
                pages.clear()
            return super().__getattribute__(name)

    access = ClearingAccess(0, "known", 1, None, False)
    assert list(_encode(residency, pages, 1, [access])) == [0]
    assert not pages


def test_compact_encoder_rejects_out_of_range_code_before_narrowing(residency: ModuleType) -> None:
    from nca.memory.replay import _encode

    with pytest.raises(ValueError, match="does not fit"):
        _encode(residency, {"a": {1: 2**31}}, 2**31, [Access(0, "a", 1, None, False)])


def test_labeled_pages_preserve_interleaved_codes_and_missing_keys(residency: ModuleType) -> None:
    sizes = {("a", 7): 3, ("b", 7): 8, ("a", 2): 5}
    log = [Access(i, channel, address, None, False, wrote=i == 0)
           for i, (channel, address) in enumerate([*sizes, ("a", 7), ("a", 2)])]
    replay = ResidencyReplay(sizes, (3, 5, 8, 12))
    expected = replay.run_encoded(array("q", [~0, 1, 2, 0, 2]))
    assert replay.run(iter(log)) == expected
    assert ResidencyTrace(sizes, iter(log)).run((3, 5, 8, 12)) == expected
    for key in (("c", 7), ("b", 2)):
        with pytest.raises(KeyError) as missing:
            replay.run([Access(0, *key, None, False)])
        assert missing.value.args == (key,)


@pytest.mark.parametrize("entries", [None, 0, 1, 9, 64])
def test_replay_matches_durable_working_memory(
        residency: ModuleType, tmp_path: Path, entries: int | None) -> None:
    rng = Random(903)
    channels = {"left": None, "right": None}

    def encode(item: object) -> bytes:
        assert isinstance(item, bytes)
        return item

    codec = Codec(encode, bytes)
    sizes = {(channel, step): rng.choice((0, 1, 2, 5, 24))
             for step in range(32) for channel in channels}
    reads = [rng.choices(list(sizes)[:2 * step + 2], k=7) for step in range(32)]
    budgets = (48, 0, 1, 2, 8, 24, 1000, 0)
    actual = []
    for index, budget in enumerate(budgets):
        store = Store(tmp_path / f"{index}.sqlite", capacity_bytes=100_000)
        try:
            memory = WorkingMemory(channels, store=store, codecs=dict.fromkeys(channels, codec),
                                   resident_bytes=budget, resident_entries=entries, log=300)
            for step, batch in enumerate(reads):
                for channel in channels:
                    memory.write(channel, bytes(sizes[channel, step]))
                memory.flush()
                for channel, address in batch:
                    assert memory.at(channel, address) == bytes(sizes[channel, address])
                memory.advance()
            actual.append(memory.paging.misses)
            trace = tuple(memory.accesses)
        finally:
            store.close()
    replay = ResidencyReplay(sizes, budgets, resident_entries=entries)
    assert replay.run(trace) == ResidencyReport(224, tuple(actual))


def test_replay_cold_reads_empty_inputs_and_zero_byte_pages(residency: ModuleType) -> None:
    zero, large = ("page", 0), ("page", 1)
    replay = ResidencyReplay({zero: 0, large: 8}, (0, 7, 8, 0))
    trace = array("q", [0, 0, ~1, 0, 1, 1])
    expected = ResidencyReport(5, (4, 4, 1, 4))
    assert replay.run_encoded(memoryview(trace)) == expected
    accesses = (Access(0, *(zero if token == 0 else large), None, True, wrote=token < 0)
                for token in trace)
    assert replay.run(accesses) == expected
    assert replay.run(()) == ResidencyReport(0, (0, 0, 0, 0))
    assert ResidencyReplay({}, (0,)).run(()) == ResidencyReport(0, (0,))
    assert ResidencyReplay({zero: 0, large: 8}, ()).run_encoded(trace) == ResidencyReport(5, ())


@pytest.mark.parametrize("length", [7, 8, 9, 15, 16, 17, 31, 32, 33])
def test_repeated_touches_across_tree_boundaries(residency: ModuleType, length: int) -> None:
    # Moving the large page must never temporarily count it twice. The
    # zero-byte page can still displace it under the entry limit.
    largest = 2**63 - 1
    sizes = {("page", 0): largest, ("page", 1): 0}
    trace = array("q", ([~0, 0, 0, ~1, 0, 1] * length)[:length])
    reads = sum(token >= 0 for token in trace)
    for entries in (1, 2):
        replay = ResidencyReplay(sizes, (largest, largest - 1), resident_entries=entries)
        displaced = sum(token >= 0 and token != (prior if prior >= 0 else ~prior)
                        for prior, token in zip(trace, trace[1:]))
        full_budget_misses = displaced if entries == 1 else 0
        assert replay.run_encoded(trace) == ResidencyReport(reads, (full_budget_misses, reads))


def test_replay_keeps_full_width_byte_accounting(residency: ModuleType) -> None:
    largest = 2**63 - 1
    replay = ResidencyReplay({("page", 0): largest - 2, ("page", 1): 2},
                             (largest - 2, largest - 1, largest))
    assert replay.run_encoded(array("q", [~0, ~1, 0, 1])) == ResidencyReport(2, (2, 2, 0))


@pytest.mark.parametrize(("sizes", "trace", "budgets"), [
    ((-1,), (0,), (1,)),
    ((2**63 - 1, 1), (0,), (1,)),
    ((1,), (0, 1), (1,)),
    ((1,), (0, -(2**63)), (1,)),
    ((1,), (0,), (-1,)),
    ((1,), (0,), (2, 1)),
])
def test_native_invalid_trace_leaves_output_untouched(
        residency: ModuleType, sizes: tuple[int, ...], trace: tuple[int, ...],
        budgets: tuple[int, ...]) -> None:
    misses = array("q", [-1]) * len(budgets)
    with pytest.raises(residency.ResidencyError):
        residency.replay(array("q", sizes), array("q", trace), array("q", budgets), misses)
    assert list(misses) == [-1] * len(budgets)


@pytest.mark.parametrize("rows", [
    [0, 7, 0], [2, 7, 0], [0, 7, 2, 1, 7, 4], [1, 7, 2, 2, 7, 4],
    [0, 7], [-1, 7, 2], [3, 7, 2], [0, 8, 2], [0, 7, -1],
    [0, 7, 2, 0, 7, 4], [2, 7, 2, 0, 7, 4],
    [0, 7, 2, 1, 7, 1], [0, 7, 2, 2, 7, 5],
])
def test_read_replay_validates_snapshot_before_output(residency: ModuleType, rows: list[int]) -> None:
    points = array("q", [0, 7, 1, 7, 0, 7])
    misses = array("q", [-1])
    with pytest.raises(residency.ResidencyError):
        residency.replay_reads(points, array("q", rows), array("q", [8]), misses, 2)
    assert misses[0] == -1


def test_indexed_read_codes_match_wide_replay(residency: ModuleType) -> None:
    rng = Random(289)
    pages = [(channel, 2**62 + address) for channel in range(3) for address in range(17)]
    sizes = array("q", (rng.randrange(32) for _ in pages))
    points, rows, codes = array("q"), array("q"), array("q")
    end = 0
    for request in range(4096):
        if request % 5 == 0:
            points.extend((3, request))
            continue
        code = rng.randrange(len(pages))
        points.extend(pages[code])
        end += sizes[code]
        rows.extend((request, pages[code][1], end))
        codes.append(code)
    budgets = array("q", [0, 12, 256, sum(sizes)])
    for cap in (0, 7, len(pages)):
        expected = array("q", [-1]) * len(budgets)
        actual = array("q", [-2]) * len(budgets)
        assert residency.replay(sizes, codes, budgets, expected, cap) == len(codes)
        assert residency.replay_reads(points, rows, budgets, actual, cap) == len(codes)
        assert actual == expected


def test_missing_requests_respect_snapshot_visibility(residency: ModuleType) -> None:
    points = array("q", [0, -7, 1, -7, 0, -7, 1, -7])
    budgets, misses = array("q", [0]), array("q", [-1])
    rows = array("q", [1, -7, 0, 3, -7, 0])
    assert residency.replay_reads(points, rows, budgets, misses, 1) == 2
    assert misses[0] == 1
    points[4] = -1
    with pytest.raises(residency.ResidencyError):
        residency.replay_reads(points, rows, budgets, misses, 1)
    assert misses[0] == 1


def test_snapshot_collisions_distinguish_absent_and_repeated_pages(residency: ModuleType) -> None:
    # All three pairs hash to zero. The first request has no result.
    first = (0, 0)
    second = (1, 6238072747940578789)
    absent = (3, 2185194620014831856)
    points = array("q", absent + first + second + first)
    rows = array("q", [1, 0, 1, 2, second[1], 3, 3, 0, 4])
    budgets, misses = array("q", [1, 3]), array("q", [-1, -1])
    assert residency.replay_reads(points, rows, budgets, misses, 2) == 3
    assert list(misses) == [3, 2]
    for hidden in (first, second):
        points[:2] = array("q", hidden)
        with pytest.raises(residency.ResidencyError):
            residency.replay_reads(points, rows, budgets, misses, 2)
        assert list(misses) == [3, 2]


def test_point_snapshot_owns_directory_and_log(residency: ModuleType) -> None:
    maximum = 2**63 - 1
    points = array("q", [0, maximum, 1, maximum])
    sizes = array("q", [4, 0])
    log = array("q", [0, ~maximum, 0, maximum, 1, maximum, 0, maximum])
    budgets = (4, 0, 3, 4)
    expected = [replay_points(points, sizes, log, budgets, resident_entries=n) for n in (0, 1, 2)]
    snapshot = ResidencyTrace.from_points(memoryview(points), memoryview(sizes), memoryview(log))
    for buffer in (points, sizes, log):
        del buffer[:]
    for n, report in enumerate(expected):
        assert snapshot.run(budgets, resident_entries=n) == report
    assert ResidencyTrace.from_points(points, sizes, log).run([0]) == ResidencyReport(0, (0,))
    with pytest.raises(TypeError):
        ResidencyTrace.from_points(points, array("I", [0, 0]), log)
    with pytest.raises(residency.ResidencyError):
        ResidencyTrace.from_points(array("q", [0, 0]), array("q", [-1]), log)


@pytest.mark.parametrize(("name", "width"), [("capture_compact", "i"), ("capture_points", "q")])
def test_capture_publishes_only_complete_codes(residency: ModuleType, name: str, width: str) -> None:
    capture = getattr(residency, name)
    points = array("q", [1, 0, 0, 0])
    sizes = array("q", [4, 5])
    log = array("q", [0, ~0, 1, 0])
    output = array(width, [7, 8])
    for invalid in (log[:-1], log[:2], array("q", [0, ~0, 1, 1])):
        with pytest.raises(residency.ResidencyError):
            capture(points, sizes, invalid, output)
        assert list(output) == [7, 8]
    capture(points, sizes, log, output)
    assert list(output) == [~1, 0]


def test_address_replay_uses_both_fields_and_full_width_writes(residency: ModuleType) -> None:
    largest = 2**63 - 1
    sizes = array("q", [1, 0, 9])
    points = array("q", [0, largest, 1, largest, 0, 0])
    accesses = array("q", [0, ~largest, 1, largest, 0, largest, 0, ~0, 0, largest, 0, 0])
    codes = array("q", [~0, 1, 0, ~2, 0, 2])
    for cap in (None, 0, 1, 2):
        budgets = (10, 9, 1, 0, 9)
        expected = ResidencyReplay({("a", largest): 1, ("b", largest): 0, ("a", 0): 9},
                                   budgets, resident_entries=cap).run_encoded(codes)
        assert replay_points(points, sizes, memoryview(accesses), budgets, resident_entries=cap) == expected
    empty = array("q")
    assert replay_points(empty, empty, empty, [0]) == ResidencyReport(0, (0,))


@pytest.mark.parametrize(("points", "accesses"), [
    ([0, 1, 0, 1], [0, 1]), ([0, 1, 1], []), ([0, 1], []),
    ([-1, 0, 1, 0], []), ([0, -1, 1, 0], []),
    ([0, 1, 1, 0], [0]), ([0, 1, 1, 0], [1, 0, 0, 0]),
])
def test_address_replay_rejects_invalid_directory_or_access_before_output(
        residency: ModuleType, points: list[int], accesses: list[int]) -> None:
    misses = array("q", [-1])
    with pytest.raises(residency.ResidencyError):
        residency.replay_points(array("q", points), array("q", [1, 2]), array("q", accesses),
                                array("q", [3]), misses, 2)
    assert misses[0] == -1


def test_journal_bucket_collisions_preserve_page_identity(residency: ModuleType) -> None:
    # Each address equals the channel hash, placing all three in bucket zero.
    first = (0, 0)
    second = (1, 6238072747940578789)
    missing = (3, 2185194620014831856)
    pages = array("q", first + second)
    sizes = array("q", [1, 2])
    accesses = array("q", first + second + first + first)
    budgets = array("q", [0, 1, 3])
    misses = array("q", [-1] * 3)
    assert residency.replay_points(pages, sizes, accesses, budgets, misses, 2) == 4
    assert list(misses) == [4, 3, 2]
    with pytest.raises(residency.ResidencyError):
        residency.replay_points(pages, sizes, accesses + array("q", missing), budgets, misses, 2)
    with pytest.raises(residency.ResidencyError):
        residency.replay_points(pages + array("q", first), array("q", [1, 2, 3]), accesses, budgets, misses, 2)
    assert list(misses) == [4, 3, 2]


def test_captured_trace_owns_page_order_and_restarts_each_policy(residency: ModuleType) -> None:
    sizes = {("b", 0): 9, ("a", 0): 1}
    log = [Access(i, channel, 0, None, False, i == 0) for i, channel in enumerate("baaba")]
    trace = ResidencyTrace(sizes, iter(log))
    cases = [((10, 1, 9, 1), None), ((1, 10), 1), ((), 0), ((10,), 0)]
    expected = [ResidencyReplay(sizes, limits, resident_entries=cap).run(log) for limits, cap in cases]
    sizes.clear()
    log.clear()
    with pytest.raises(ValueError):
        trace.run([-1])
    with pytest.raises(ValueError):
        trace.run([10], resident_entries=-1)
    for (limits, cap), report in zip(cases * 2, expected * 2, strict=True):
        assert trace.run(limits, resident_entries=cap) == report
    with pytest.raises(KeyError):
        ResidencyTrace({}, [Access(0, "missing", 0, None, False)])


def test_replay_requires_native_engine(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NCA_NATIVE", "0")
    with pytest.raises(ImportError, match="residency"):
        ResidencyReplay({}, ())
    with pytest.raises(ImportError, match="residency"):
        ResidencyTrace({}, ())


@pytest.mark.parametrize("width", ["i", "q"])
def test_packed_hindsight_matches_log_with_rewrites_and_first_reads(residency: ModuleType, width: str) -> None:
    from nca.memory import hindsight, hindsight_into

    keys = [("a", 0), ("b", 0), ("c", 1), ("unused", 9)]
    written = array("q", (address for _, address in keys))
    rng = Random(937)
    for length in (0, 1, 5, 20, 500):
        steps = array("q", (1 + index // 4 for index in range(length)))
        trace = array(width, (rng.choice((0, 1, 2, 1, 0, ~0, ~2)) for _ in steps))
        log = [Access(step, *keys[token if token >= 0 else ~token], None, False, token < 0)
               for step, token in zip(steps, trace)]
        end = length + 2
        expected = list(hindsight(log, end))
        output = array("q", [-1]) * (9 * length)
        count = hindsight_into(written, steps, trace, end, output)
        assert count == len(expected)
        for index, lesson in enumerate(expected):
            row = output[9 * index:9 * (index + 1)]
            use = lesson.use
            assert list(row) == [use.written, use.reads, *use.last, *([0] * (4 - len(use.last))),
                                 lesson.since, lesson.wait, int(lesson.known)]
        assert all(value == -1 for value in output[9 * count:])


@pytest.mark.parametrize(("times", "codes", "end", "capacity"), [
    ([0, 1], [0, 1], 2, 18), ([0, 1], [0, -(2**63)], 2, 18), ([1, 0], [0, 0], 2, 18),
    ([0, 1], [0, 0], 0, 18), ([0], [0, 0], 2, 18), ([0, 1], [0, 0], 2, 17),
])
def test_hindsight_rejects_invalid_trace_before_writing(
        residency: ModuleType, times: list[int], codes: list[int], end: int, capacity: int) -> None:
    from nca.memory import hindsight_into

    output = array("q", [-1]) * capacity
    for width, bits in (("i", 32), ("q", 64)):
        trace = array(width, (-(2 ** (bits - 1)) if code == -(2**63) else code for code in codes))
        with pytest.raises(residency.ResidencyError):
            hindsight_into(array("q", [0]), array("q", times), memoryview(trace), end, output)
        assert output == array("q", [-1]) * capacity


def test_group_replay_matches_online_counts_and_preserves_state(residency: ModuleType) -> None:
    from nca.memory import Groups

    rng = Random(432)
    for _ in range(96):
        pages = rng.randrange(1, 21)
        width = rng.randrange(1, 6)
        groups: Groups[int] = Groups(partners=width, items=rng.randrange(24), together=rng.randrange(12),
                                     least=rng.randrange(4), share=rng.choice((0.0, 0.2, 0.5, 1.0)))
        steps, trace = array("q"), array("q")
        for step in range(rng.randrange(30)):
            row = rng.choices(range(-pages, pages), k=rng.randrange(22))
            groups.together([token for token in row if token >= 0])
            steps.extend([step] * len(row))
            trace.extend(row)
        expected = [groups.of(page) for page in range(pages)]
        output = array("q", [99]) * (width * pages)
        assert groups.replay_into(steps, trace, output) == sum(map(len, expected))
        for page, row_expected in enumerate(expected):
            assert groups.of(page) == row_expected
            assert tuple(output[page * width:(page + 1) * width]) == row_expected + (-1,) * (width - len(row_expected))


def test_group_replay_resets_evicted_owners_but_counts_the_entire_step(residency: ModuleType) -> None:
    from nca.memory import Groups

    groups: Groups[int] = Groups(partners=2, items=2, least=1, share=0.0)
    groups.together([2, 3])
    steps = array("q", [0, 0, 1, 1, 2, 2, 2, 2])
    trace = array("q", [0, 1, 2, 3, 2, 2, 0, 3])
    output = array("q", [99]) * 8
    assert groups.replay_into(steps, trace, output) == 4
    assert output.tolist() == [2, 3, -1, -1, -1, -1, 2, 0]
    assert groups.of(2) == (3,)


@pytest.mark.parametrize(("times", "tokens", "cells"), [
    ([0], [], 4), ([0, -1], [0, 1], 4), ([2, 1], [1, 0], 4), ([1], [2], 4),
    ([0, 1], [0, -(2**63)], 4), ([1], [0], 3), ([1], [0], 0),
])
def test_group_replay_rejects_malformed_logs_before_output(
        residency: ModuleType, times: list[int], tokens: list[int], cells: int) -> None:
    from nca.memory import Groups

    output = array("q", [42]) * cells
    with pytest.raises(residency.ResidencyError):
        Groups[int](partners=2).replay_into(array("q", times), array("q", tokens), output)
    assert output.tolist() == [42] * cells


def test_group_replay_requires_native_execution(monkeypatch: pytest.MonkeyPatch) -> None:
    from nca.memory import Groups

    monkeypatch.setenv("NCA_NATIVE", "0")
    with pytest.raises(ImportError, match="native"):
        Groups[int]().replay_into(array("q"), array("q"), array("q"))


def test_prefetch_keeps_rank_and_filters_each_miss_independently(residency: ModuleType) -> None:
    from nca.memory import Groups, ReadTogether

    policy = ReadTogether(Groups(partners=6))
    channels = array("q", [4, 4, 8, 4, 4])
    rows = array("q", [0, 3, 2, 3, 4, 1, 3, -1, 0, -1, -1, -1] + [-1] * 18)
    output = array("q", [99]) * 18
    assert policy.prefetch_into(channels, bytes([1, 1, 1, 1, 0]), rows,
                                array("q", [0, 1, 0]), output) == 6
    assert list(output) == [3, 1, -1, -1, -1, -1, 3, 0, -1, -1, -1, -1, 3, 1, -1, -1, -1, -1]


@pytest.mark.parametrize(("last", "peer"), [(-1, 0), (2, 0), (1, -2), (1, 2)])
def test_prefetch_validates_before_writing(residency: ModuleType, last: int, peer: int) -> None:
    output = array("q", [99, 99])
    with pytest.raises(residency.ResidencyError):
        residency.prefetch(array("q", [0, 0]), bytes([1, 1]), array("q", [1, peer]),
                           array("q", [0, last]), output, 1)
    assert list(output) == [99, 99]


@pytest.mark.parametrize(("budget", "entries"), [(0, 0), (0, 3), (4, 10), (100, 2), (50, 7)])
def test_dependent_prefetch_matches_ordered_admission(residency: ModuleType, budget: int, entries: int) -> None:
    from collections import OrderedDict

    from nca.memory import Groups, ReadTogether

    rng = Random(416)
    width = 8
    policy = ReadTogether(Groups(partners=width))
    for _ in range(20):
        channels = array("q", (rng.randrange(3) for _ in range(12)))
        sizes = array("q", (rng.choice((0, 1, 3, 19)) for _ in channels))
        rows = array("q", (rng.randrange(-1, len(sizes)) for _ in range(width * len(sizes))))
        requests = array("q", (rng.randrange(len(sizes)) for _ in range(128)))
        expected = array("q")
        held: OrderedDict[int, int] = OrderedDict()
        for page in requests:
            if page in held:
                held.move_to_end(page)
                expected.append(0)
                continue
            peers = {peer for peer in rows[page * width:(page + 1) * width]
                     if peer >= 0 and peer != page and channels[peer] == channels[page] and peer not in held}
            expected.append(len(peers) + 1)
            for admitted in [*sorted(peers), page]:
                held[admitted] = sizes[admitted]
            while len(held) > entries or sum(held.values()) > budget:
                held.popitem(last=False)
        output = array("q", [-1]) * len(requests)
        assert policy.replay_into(channels, sizes, rows, requests, output,
                                  budget=budget, entries=entries) == expected.count(0)
        assert output == expected


def test_dependent_prefetch_rejects_invalid_late_row_before_publication(residency: ModuleType) -> None:
    output = array("q", [-1, -1])
    with pytest.raises(residency.ResidencyError):
        residency.replay_prefetch(array("q", [0, 0]), array("q", [1, 2]), array("q", [1, 2]),
                                  array("q", [0, 1]), output, 1, 3, 2)
    assert list(output) == [-1, -1]
