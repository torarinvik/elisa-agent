import json
import multiprocessing
import subprocess
import sys
import time
from pathlib import Path

import numpy as np
import pytest

from nca.memory.blocks import BlockLibrary, KeyIndex, PartStore, admit, choose, join, shortlist


class Scaled:
    """A stand-in block: its input times a number."""

    def __init__(self, by: int) -> None:
        self.by = by

    def __call__(self, given: int) -> int:
        return given * self.by


def save(block: object, path: Path) -> None:
    assert isinstance(block, Scaled)
    path.write_text(json.dumps(block.by))


def load(path: Path) -> object:
    return Scaled(json.loads(path.read_text()))


def library(folder: Path, resident: int = 8) -> BlockLibrary:
    return BlockLibrary(folder, save, load, resident)


def test_an_experts_reading_is_unchanged_by_any_blocks_added_after(tmp_path: Path) -> None:
    held = library(tmp_path)
    held.add("a", Scaled(2))
    held.add("b", Scaled(3))
    held.register("first", ["a", "b"])
    before = [held.read(held.reading("first"), given) for given in range(-5, 6)]
    for extra in range(40):
        held.add(f"later {extra}", Scaled(extra))
    again = library(tmp_path)
    assert [again.read(again.reading("first"), given) for given in range(-5, 6)] == before
    assert before[7] == [4, 6]


def test_a_name_that_has_a_block_keeps_it(tmp_path: Path) -> None:
    held = library(tmp_path)
    held.add("a", Scaled(2))
    with pytest.raises(ValueError):
        held.add("a", Scaled(9))
    assert library(tmp_path).read(["a"], 5) == [10]


def test_only_the_blocks_read_are_loaded_and_no_more_than_allowed_are_held(tmp_path: Path) -> None:
    held = library(tmp_path)
    for at in range(100):
        held.add(str(at), Scaled(at))
    again = library(tmp_path, resident=3)
    assert again.read(["7", "50"], 2) == [14, 100] and again.loads == 2
    assert again.read(["50", "7"], 1) == [50, 7] and again.loads == 2
    for at in range(20):
        again.get(str(at))
        assert len(again.held()) <= 3
    with pytest.raises(ValueError):
        again.read(["1", "2", "3", "4"], 1)


def test_a_block_is_taken_away_only_when_no_expert_reads_it(tmp_path: Path) -> None:
    held = library(tmp_path)
    for name, by in (("a", 2), ("b", 3), ("c", 5)):
        held.add(name, Scaled(by))
    held.register("first", ["a", "b"])
    with pytest.raises(ValueError):
        held.remove("a")
    held.remove("c")
    assert held.read(held.reading("first"), 4) == [8, 12] and "c" not in held
    with pytest.raises(KeyError):
        held.register("second", ["c"])
    held.forget("first")
    held.remove("a")
    assert library(tmp_path).names() == ("b",)


def test_the_chosen_reading_has_no_more_loss_than_the_experts_own() -> None:
    assert choose({"own": 0.5, "few": 0.3, "all": 0.4}, "own") == "few"
    assert choose({"own": 0.2, "few": 0.2, "all": 0.4}, "own") == "own"
    for losses in ({"own": 0.1, "few": 0.9}, {"own": 0.9, "few": 0.1}, {"own": 0.5}):
        picked = choose(losses, "own")
        assert losses[picked] <= losses["own"] and all(losses[picked] <= loss for loss in losses.values())


def test_the_blocks_most_read_are_given_first(tmp_path: Path) -> None:
    held = library(tmp_path)
    for name in "abc":
        held.add(name, Scaled(1))
    held.register("first", ["a", "b"])
    held.register("second", ["b"])
    assert held.most_read(2) == ("b", "a") and held.most_read(5) == ("b", "a")
    held.forget("second")
    held.forget("first")
    assert library(tmp_path).most_read(3) == ()


def test_the_names_nearest_a_query_are_found_after_reopening(tmp_path: Path) -> None:
    index = KeyIndex(tmp_path, 3)
    assert index.nearest(np.zeros(3), 2) == ()
    for at in range(50):
        index.add(f"name {at}", np.array([at, 0.0, 1.0]))
    again = KeyIndex(tmp_path, 3)
    assert len(again) == 50
    assert again.nearest(np.array([20.2, 0.0, 1.0]), 3) == ("name 20", "name 21", "name 19")
    assert len(again.nearest(np.zeros(3), 80)) == 50
    with pytest.raises(ValueError):
        again.add("wide", np.zeros(4))


def test_a_part_that_changes_is_written_back_and_few_are_held(tmp_path: Path) -> None:
    parts = PartStore(tmp_path, save, load, resident=2)
    for at in range(6):
        parts.put(str(at), Scaled(at))
        assert len(parts.held()) <= 2
    part = parts.get("1")
    assert isinstance(part, Scaled) and part.by == 1
    parts.put("1", Scaled(11))
    again = PartStore(tmp_path, save, load, resident=2).get("1")
    assert isinstance(again, Scaled) and again.by == 11 and "5" in parts and "9" not in parts
    with pytest.raises(KeyError):
        parts.get("9")


def test_a_new_expert_is_admitted_with_the_reading_of_least_loss(tmp_path: Path) -> None:
    held = library(tmp_path / "blocks")
    held.add("a", Scaled(2))
    held.add("b", Scaled(3))
    assert admit(held, "first", Scaled(5), {"own": ((), 0.4), "few": (("a",), 0.3)}, "own") == ("a", "first")
    assert admit(held, "second", Scaled(7), {"own": ((), 0.2), "few": (("a", "b"), 0.2)}, "own") == ("second",)
    assert held.read(held.reading("first"), 2) == [4, 10] and held.readers("a") == ("first",)
    with pytest.raises(ValueError):
        admit(held, "first", Scaled(1), {"own": ((), 0.1)}, "own")


def test_the_blocks_tried_are_the_nearest_and_the_most_read_and_no_more(tmp_path: Path) -> None:
    held, index = library(tmp_path / "blocks"), KeyIndex(tmp_path / "keys", 2)
    for at in range(200):
        held.add(str(at), Scaled(at))
        index.add(str(at), np.array([at, 0.0]))
    held.register("one", ["150"])
    held.register("two", ["150", "3"])
    assert shortlist(held, index, np.array([10.1, 0.0]), 3, 2) == ("10", "11", "9", "150", "3")
    assert shortlist(held, index, np.array([149.9, 0.0]), 2, 1) == ("150", "149")


def test_a_joined_expert_reads_the_best_blocks_offered_only_where_that_is_better(tmp_path: Path) -> None:
    held = library(tmp_path)
    for name, by in (("a", 2), ("b", 3), ("c", 5)):
        held.add(name, Scaled(by))
    held.register("earlier", ["a"])
    before = held.read(held.reading("earlier"), 7)
    asked: list[tuple[tuple[str, ...], bool]] = []

    def teach(reads: tuple[str, ...], new: bool) -> tuple[object, float, object]:
        asked.append((tuple(reads), new))
        assert len(held.read(reads, 1)) == len(reads)
        loss = {(): 0.5, ("a",): 0.9, ("b",): 0.2, ("c",): 0.4, ("b", "c"): 0.1}[tuple(reads)]
        return (Scaled(11) if new else None), loss, f"over {','.join(reads) or 'nothing'}"

    reads, rest, losses = join(held, "new", teach, offered=["a", "b", "c", "b", "missing"])
    assert reads == ("b", "c", "new") and rest == "over b,c" and losses == {"own": 0.5, "beside": 0.1}
    assert asked == [((), True), (("a",), False), (("b",), False), (("c",), False), (("b", "c"), True)]
    assert held.read(held.reading("new"), 1) == [3, 5, 11] and held.read(held.reading("earlier"), 7) == before

    def worse(reads: tuple[str, ...], new: bool) -> tuple[object, float, object]:
        return (Scaled(13) if new else None), 0.3 if not reads else 0.3 + len(reads), None

    assert join(held, "plain", worse, offered=["a"])[0] == ("plain",)
    assert join(held, "alone", worse)[0] == ("alone",) and held.read(held.reading("earlier"), 7) == before


def test_a_joining_that_cannot_end_leaves_the_library_as_it_was(tmp_path: Path) -> None:
    held = library(tmp_path)
    held.add("a", Scaled(2))

    def stopped(reads: tuple[str, ...], new: bool) -> tuple[object, float, object]:
        if reads:
            raise RuntimeError("out of time")
        return Scaled(3), 0.5, None

    def lossless(reads: tuple[str, ...], new: bool) -> tuple[object, float, object]:
        return Scaled(3), float("nan"), None

    with pytest.raises(RuntimeError, match="out of time"):
        join(held, "new", stopped, offered=["a"])
    with pytest.raises(ValueError, match="number"):
        join(held, "new", lossless)
    with pytest.raises(ValueError, match="number"):
        choose({"own": 0.5, "few": float("nan")}, "own")
    with pytest.raises(ValueError, match="already has a block"):
        join(held, "a", stopped)
    assert library(tmp_path).names() == ("a",)


def test_what_a_killed_writer_left_half_done_is_not_seen_again(tmp_path: Path) -> None:
    held = library(tmp_path)
    held.add("a", Scaled(2))
    held.register("first", ["a"])
    log = tmp_path / "index.log"
    whole = log.read_bytes()
    for torn in range(1, 40):
        log.write_bytes(whole + (b'["add", "a longer name than the one that follows"]\n')[:torn])
        again = library(tmp_path)
        assert again.names() == ("a",)
        again.add("b", Scaled(3))
        assert log.read_bytes() == whole + b'["add", "b"]\n'
        assert library(tmp_path).names() == ("a", "b")
    log.write_bytes(whole + b'["add"]\n')
    with pytest.raises(ValueError, match="log"):
        library(tmp_path)


def test_a_key_without_its_name_is_written_over(tmp_path: Path) -> None:
    index = KeyIndex(tmp_path, 2)
    index.add("near", np.array([1.0, 1.0]))
    with (tmp_path / "keys.f32").open("ab") as keys:
        keys.write(b"\0" * 11)
    again = KeyIndex(tmp_path, 2)
    again.add("far", np.array([5.0, 5.0]))
    assert KeyIndex(tmp_path, 2).nearest(np.array([4.0, 4.0]), 2) == ("far", "near")
    with pytest.raises(ValueError):
        again.add("wide", np.zeros(3))
    with pytest.raises(ValueError):
        again.nearest(np.zeros(3), 1)


def _join(folder: str, name: str) -> None:
    held = library(Path(folder))
    for at in range(12):
        held.add(f"{name} {at}", Scaled(at))
        held.register(f"{name} reads {at}", [f"{name} {at}"])


def test_processes_take_turns_and_killed_ones_leave_whole_lines(tmp_path: Path) -> None:
    context = multiprocessing.get_context("spawn")
    writers = [context.Process(target=_join, args=(str(tmp_path), name)) for name in ("left", "right", "gone")]
    for writer in writers:
        writer.start()
    while "gone 2" not in library(tmp_path).names():
        time.sleep(0.001)
    writers[2].kill()
    for writer in writers:
        writer.join()
    assert [writer.exitcode for writer in writers[:2]] == [0, 0]
    held = library(tmp_path)
    assert {f"{name} {at}" for name in ("left", "right") for at in range(12)} <= set(held.names())
    for name in held.names():
        assert held.read([name], 1) == [int(name.split()[1])]


def test_a_full_disk_leaves_the_library_as_it_was(tmp_path: Path) -> None:
    held = library(tmp_path)
    for at in range(20):
        held.add(str(at), Scaled(at))
    before = (tmp_path / "index.log").read_bytes()
    code = (f"import resource, signal, sys; sys.path[:0] = {[str(Path(__file__).parent)]!r}\n"
            "from pathlib import Path\nfrom test_blocks import Scaled, library\n"
            f"held = library(Path({str(tmp_path)!r}))\n"
            "signal.signal(signal.SIGXFSZ, signal.SIG_IGN)\n"
            f"resource.setrlimit(resource.RLIMIT_FSIZE, ({len(before) + 5}, resource.RLIM_INFINITY))\n"
            "try:\n    held.add('one more', Scaled(1))\nexcept OSError:\n    print('refused', len(held.names()))\n")
    done = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, check=True)
    assert done.stdout == "refused 20\n"
    assert (tmp_path / "index.log").read_bytes() == before
    again = library(tmp_path)
    again.add("one more", Scaled(1))
    assert len(again.names()) == 21
