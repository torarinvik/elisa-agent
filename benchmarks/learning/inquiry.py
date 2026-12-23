"""Judge live: an inquiring learner run against a world library in one native call (§54).

Run with ``benchmarks/episode_cpu.py learning.inquiry:judging --kernel inquiry --entry run``, ``PYTHONPATH`` naming the ``benchmarks`` folder and ``NCA_BENCH_WORLD`` naming the
test world built from ``tests/learning/inquiry/inquiry_world.elisa``. Each run is one learner, started
empty, choosing among three offers over six probes for the world's 400 steps, with sets of up
to two probes; it is checked against the choices and view the first run made.
"""

from __future__ import annotations

import os
from collections.abc import Callable
from itertools import combinations
from math import isclose
from pathlib import Path
from random import Random

import numpy as np

from nca.learning.inquiry import (
    IndexedInquiryReplay, IndexedInquirySession, Inquiry, InquiryActionCatalog, World, WorldRun, replay_indexed_inquiry,
)
from nca.learning.relevance import Relevance

STEPS = 400


def judging() -> tuple[Callable[[], int], Callable[[], None]]:
    """A fresh learner judging every step of the world."""
    world = World(Path(os.environ["NCA_BENCH_WORLD"]))
    expected = world.inquire(steps=STEPS, probes=6, largest=2, seed=1)
    latest: list[WorldRun] = [expected]

    def run() -> int:
        latest[0] = world.inquire(steps=STEPS, probes=6, largest=2, seed=1)
        return STEPS

    def check() -> None:
        if latest[0] != expected:
            raise RuntimeError("a run judged otherwise than the first")

    return run, check


def replaying() -> tuple[Callable[[], int], Callable[[], None]]:
    """Count a fresh batch of 64 coded judgements and vote on four alternatives (§53)."""
    return _replaying(8, 3)


def replaying_narrow() -> tuple[Callable[[], int], Callable[[], None]]:
    """Exercise a narrow view with a larger configured set bound."""
    return _replaying(2, 64)


def replay_choice() -> tuple[Callable[[], int], Callable[[], None]]:
    """Count the standard history and choose among the same four alternatives."""
    return _replaying(8, 3, choose=True)


def _replaying(width: int, largest: int, *, choose: bool = False) -> tuple[Callable[[], int], Callable[[], None]]:
    from random import Random

    import numpy as np

    from nca.learning.relevance import Relevance

    rng = Random(712)
    rows = np.array([[rng.randrange(3) for _ in range(width)] for _ in range(64)], dtype=np.int64)
    actions = np.arange(64, dtype=np.int64) % 4
    verdicts = np.arange(64) % 3 == 0
    asked, about = np.tile(rows[-1], (4, 1)), np.arange(4, dtype=np.int64)
    pairs = [(tuple(rows[-1].tolist()), action) for action in range(4)]
    reference = Relevance(width, largest=largest, apart=True, odds=True)
    for row, action, good in zip(rows.tolist(), actions.tolist(), verdicts.tolist(), strict=True):
        reference.judge(tuple(row), action, good)
    expected = np.array([reference.votes(*pair) for pair in pairs])
    latest = np.empty_like(expected)
    expected_index = reference.choose(pairs, Random(712))
    selected = -1

    def run() -> int:
        nonlocal latest, selected
        learner = Relevance(width, largest=largest, apart=True, odds=True, coded=True)
        learner.judge_rows(rows, actions, verdicts)
        if choose:
            selected = learner.choose(pairs, Random(712))
        else:
            latest = learner.votes_rows(asked, about)
        return len(rows)

    def check() -> None:
        if choose:
            if selected != expected_index:
                raise RuntimeError("replay choice differs from independent action histories")
        elif not np.array_equal(latest, expected):
            raise RuntimeError("replayed votes differ from independent action histories")

    return run, check


def _looking(count: int, price: float, largest: int, keep: float) -> Inquiry:
    """A learner of ``count`` judgements over four actions, with two joined and one turned by a pivot."""
    rng = Random(712)
    probes = tuple(range(6))
    cases = [(tuple(rng.randrange(3) for _ in probes), index % 4, index % 3 == 0) for index in range(count)]
    learner: Inquiry = Inquiry.__new__(Inquiry)
    learner.__setstate__({
        "probes": probes, "read": _reading, "turns": [probes[::-1]], "largest": largest, "keep": keep, "odds": False,
        "price": price, "limit": None, "looked": 0, "_names": {code: code for code in range(3)}, "cases": cases,
        "_codes": [row for row, _, _ in cases], "view": [1, 3, 4], "frames": {1: (0, 1)}, "same": {0: (1,)}, "pivot": {0: 2},
    })
    return learner


def _reading(row: tuple[int, ...], probe: int) -> int:
    return row[probe]


def _image(row: tuple[int, ...], action: int) -> tuple[int, ...]:
    """What the learner of ``_looking`` reads: action 1 is action 0 turned, and either way round counts as one.

    Of two ways that read alike the first counts, as action 0 has it."""
    if action not in (0, 1):
        return row
    turned = row[::-1]
    ways = (turned, row) if action == 1 else (row, turned)
    return min(ways, key=lambda way: [way[2], way[3], way[1], way[3], way[4]])


def rebuilding() -> tuple[Callable[[], int], Callable[[], None]]:
    """Resume a learner from a short saved history and vote once."""
    return _rebuilding(64)


def rebuilding_long() -> tuple[Callable[[], int], Callable[[], None]]:
    """Resume a learner from a longer saved history and vote once."""
    return _rebuilding(1024)


def _rebuilding(count: int) -> tuple[Callable[[], int], Callable[[], None]]:
    learner = _looking(count, 1.0, 2, 0.95)
    saved = learner.__getstate__()
    reference = Relevance(3, largest=2, keep=0.95, apart=True)
    for row, action, good in learner.cases:
        image = _image(row, action)
        reference.judge((image[1], image[3], image[4]), 0 if action == 1 else action, good)
    asked = (0, 1, 0, 2, 0, 0)
    turned = _image(asked, 0)
    expected = reference.votes((turned[1], turned[3], turned[4]), 0)
    latest = (0.0, 0.0)

    def run() -> int:
        nonlocal latest
        resumed: Inquiry = Inquiry.__new__(Inquiry)
        resumed.__setstate__(saved)
        latest = resumed.votes(asked, 0)
        return count

    def check() -> None:
        if not all(isclose(a, b, rel_tol=1e-12) for a, b in zip(latest, expected, strict=True)):
            raise RuntimeError(f"resumed inquiry votes {latest} differ from scalar replay {expected}")

    return run, check


def costing() -> tuple[Callable[[], int], Callable[[], None]]:
    """Compare all three-probe subsets for one action with equivalent images."""
    learner = _looking(1024, 0.5, 3, 0.0)
    candidates = list(combinations(range(6), 3))
    expected = []
    for subset in candidates:
        classes: dict[tuple[int, ...], list[int]] = {}
        for row, action, good in learner.cases:
            if action in (0, 1):
                image = _image(row, action)
                classes.setdefault(tuple(image[i] for i in subset), [0, 0])[good] += 1
        expected.append(sum(min(pair) for pair in classes.values()) + learner.price * len(classes))
    latest = np.empty(len(candidates))

    def run() -> int:
        nonlocal latest
        latest = learner.costs(candidates, 0)
        return len(candidates)

    def check() -> None:
        if not np.array_equal(latest, expected):
            raise RuntimeError("candidate costs differ from independent class counts")

    return run, check


def _appending(*, typed: bool, indexed: bool = False, indexed_votes: bool = False,
               scheduled_batches: int = 0, retained_session: bool = False, packed: bool = False,
               window_batches: int = 0, catalogued: bool = False,
               fresh_labels: bool = False) -> tuple[Callable[[], int], Callable[[], None]]:
    ends = [32, 1056] if scheduled_batches <= 2 else list(range(512, (scheduled_batches + 1) * 512, 512))
    checks = set(ends)
    rows = np.random.default_rng(712).integers(0, 3, (ends[-1], 6))
    actions = [index % 4 for index in range(len(rows))]
    flags = rows[:, 0] == 0
    verdicts = flags if typed else flags.tolist()
    pairs = [((value,), action) for value in range(3) for action in range(4)]
    reference = Relevance(1, largest=1, apart=True)
    expected = []
    for index, (row, action, good) in enumerate(zip(rows, actions, verdicts, strict=True), start=1):
        reference.judge((int(row[0]),), action, good)
        if index in checks:
            expected.append([reference.votes(*pair) for pair in pairs])
    latest: list[np.ndarray] = []
    ids = np.asarray(actions, dtype=np.int64)
    catalog = InquiryActionCatalog(range(4))
    queries = np.asarray([row for row, _ in pairs], dtype=np.int64)
    alternatives = np.asarray([action for _, action in pairs], dtype=np.int64)

    schedule: IndexedInquiryReplay | None = None
    rounds: list[tuple[np.ndarray, np.ndarray]] = []
    windows: list[IndexedInquiryReplay] = []
    if retained_session:
        full_queries = np.zeros((len(pairs), rows.shape[1]), dtype=np.int64)
        full_queries[:, 0] = queries.ravel()
        batches = [slice(start, stop) for start, stop in zip([0, *ends[:-1]], ends, strict=True)]

        spans = [(batch, slice(batch.start * rows.shape[1], batch.stop * rows.shape[1])) for batch in batches]

        def run_packed() -> int:
            rounds.clear()
            readings = memoryview(rows.ravel())
            labels = memoryview(ids)
            verdict_bytes = memoryview(flags.view(np.uint8))
            questions = memoryview(full_queries.ravel())
            asked = memoryview(alternatives)
            with IndexedInquirySession(rows.shape[1], action_count=len(catalog.actions),
                                       largest=1, price=.1, limit=1) as learner:
                for batch, span in spans:
                    rounds.append(learner.step_packed(readings[span], labels[batch], verdict_bytes[batch],
                                                      questions, asked))
            return len(rows)

        def run_retained() -> int:
            rounds.clear()
            with IndexedInquirySession(rows.shape[1], action_count=len(catalog.actions),
                                       largest=1, price=.1, limit=1) as learner:
                for batch in batches:
                    rounds.append(learner.step(rows[batch], ids[batch], flags[batch], full_queries, alternatives))
            return len(rows)

    elif scheduled_batches:
        judgment_ends = np.asarray(ends, dtype=np.int64)
        query_ends = len(pairs) * np.arange(1, scheduled_batches + 1, dtype=np.int64)
        full_queries = np.zeros((scheduled_batches * len(pairs), rows.shape[1]), dtype=np.int64)
        full_queries[:, 0] = np.tile(queries.ravel(), scheduled_batches)
        requested = np.tile(alternatives, scheduled_batches)

        if window_batches:
            boundaries = []
            first_row = first_query = 0
            for first in range(0, scheduled_batches, window_batches):
                stop = first + window_batches
                next_row, next_query = ends[stop - 1], int(query_ends[stop - 1])
                boundaries.append((slice(first_row, next_row), slice(first_query, next_query),
                                   judgment_ends[first:stop] - first_row, query_ends[first:stop] - first_query))
                first_row, first_query = next_row, next_query

            def run_windows() -> int:
                windows.clear()
                with IndexedInquirySession(rows.shape[1], action_count=len(catalog.actions),
                                           largest=1, price=.1, limit=1) as learner:
                    for judgments, observations, judgment_cuts, query_cuts in boundaries:
                        windows.append(learner.replay(rows[judgments], ids[judgments], flags[judgments], judgment_cuts,
                                                      full_queries[observations], requested[observations], query_cuts))
                return len(rows)

            if catalogued:
                # Both controls use the same rows, verdicts, labels and query ordering.
                labels = tuple(f"action-{action}" for action in range(4))
                label_catalog = InquiryActionCatalog(labels)
                incoming = tuple(labels[action] for action in actions)
                questions = tuple(labels[action] for action in requested)
                columns = [(incoming[judgments], questions[observations])
                           for judgments, observations, _, _ in boundaries]
                prepared = [] if fresh_labels else [
                    (label_catalog.prepare(judged), label_catalog.prepare(asked)) for judged, asked in columns
                ]

                def run_catalogued_windows() -> int:
                    windows.clear()
                    with IndexedInquirySession(rows.shape[1], catalog=label_catalog,
                                               largest=1, price=.1, limit=1) as learner:
                        for position, (judgments, observations, judgment_cuts, query_cuts) in enumerate(boundaries):
                            if fresh_labels:
                                judgment_labels, query_labels = columns[position]
                                judged = label_catalog.prepare(judgment_labels)
                                asked = label_catalog.prepare(query_labels)
                            else:
                                judged, asked = prepared[position]
                            windows.append(learner.replay(rows[judgments], judged, flags[judgments], judgment_cuts,
                                                          full_queries[observations], asked, query_cuts))
                    return len(rows)

        def run_schedule() -> int:
            nonlocal schedule
            schedule = replay_indexed_inquiry(rows, ids, flags, judgment_ends, full_queries, requested, query_ends,
                                              action_count=len(catalog.actions), largest=1, price=.1, limit=1)
            return len(rows)

    def run() -> int:
        learner = Inquiry(range(6), lambda row, probe: row[probe], largest=1, limit=1, coded=True, price=0.1)
        latest.clear()
        for batch in (slice(0, 32), slice(32, None)):
            if indexed:
                learner.judge_indexed_rows(rows[batch], ids[batch], flags[batch], catalog=catalog)
            else:
                learner.judge_rows(rows[batch], actions[batch], verdicts[batch])
            if learner.view != [0]:
                raise RuntimeError("expected a stable one-probe view")
            if indexed_votes:
                latest.append(learner.votes_indexed_rows(queries, alternatives, catalog=catalog))
            else:
                latest.append(np.array([learner.votes((*reading, 0, 0, 0, 0, 0), action) for reading, action in pairs]))
        return len(rows)

    def check() -> None:
        if retained_session:
            if any(view.tolist() != [0] for view, _ in rounds):
                raise RuntimeError("expected a stable one-probe view")
            votes = [values for _, values in rounds]
        elif window_batches:
            if any(window.view.tolist() != [0] or not np.all(window.lengths == 1) for window in windows):
                raise RuntimeError("expected a stable one-probe view")
            votes = np.concatenate([window.votes for window in windows]).reshape(scheduled_batches, len(pairs), 2)
        elif schedule is not None:
            if schedule.view.tolist() != [0] or not np.all(schedule.lengths == 1):
                raise RuntimeError("expected a stable one-probe view")
            votes = schedule.votes.reshape(scheduled_batches, len(pairs), 2)
        else:
            votes = latest
        if not np.array_equal(votes, expected):
            raise RuntimeError("incremental votes differ from scalar judgement replay")

    if retained_session:
        return (run_packed if packed else run_retained), check
    if window_batches:
        return (run_catalogued_windows if catalogued else run_windows), check
    return (run_schedule if scheduled_batches else run), check


def replaying_histories() -> tuple[Callable[[], int], Callable[[], None]]:
    return _replaying_histories(8, 3)


def replaying_histories_narrow() -> tuple[Callable[[], int], Callable[[], None]]:
    return _replaying_histories(2, 64)


def choosing_histories() -> tuple[Callable[[], int], Callable[[], None]]:
    return _replaying_histories(8, 3, choose=True)


def choosing_histories_narrow() -> tuple[Callable[[], int], Callable[[], None]]:
    return _replaying_histories(2, 64, choose=True)


def _reference_choice(tallies: list[tuple[float, float]], seed: int) -> int:
    """Independent majority and SplitMix64 fallback for a single decision."""
    margins = [good - bad for good, bad in tallies]
    best = max(margins)
    if best > 0:
        return margins.index(best)
    eligible = [index for index, margin in enumerate(margins) if margin == 0] or list(range(len(margins)))
    mask = (1 << 64) - 1
    word = (seed + 0x9E3779B97F4A7C15) & mask
    word = ((word ^ (word >> 30)) * 0xBF58476D1CE4E5B9) & mask
    word = ((word ^ (word >> 27)) * 0x94D049BB133111EB) & mask
    return eligible[(word ^ (word >> 31)) % len(eligible)]


def replaying_workspaces() -> tuple[Callable[[], int], Callable[[], None]]:
    """Reuse a preallocated workspace between coded replay batches."""
    return _replaying_histories(8, 3, reuse=True)


def _replaying_histories(width: int, largest: int, *, choose: bool = False, reuse: bool = False) -> tuple[Callable[[], int], Callable[[], None]]:
    """Replay independent coded inputs, including output allocation and query packing."""
    from random import Random

    import numpy as np

    from nca.learning.relevance import Relevance, RelevanceReplayWorkspace, replay_histories

    rng = Random(712)
    histories, steps = 64, 64
    rows = np.array([[[rng.randrange(3) for _ in range(width)] for _ in range(steps)]
                     for _ in range(histories)], dtype=np.int64)
    actions = np.tile(np.arange(steps, dtype=np.int64) % 4, (histories, 1))
    good = np.array([[rng.randrange(3) == 0 for _ in range(steps)] for _ in range(histories)])
    asked = np.tile(np.arange(4, dtype=np.int64), (histories, 1))
    seeds = np.arange(histories, dtype=np.int64) if choose else None
    expected = np.empty(histories, dtype=np.int64) if choose else np.empty((*asked.shape, 2))
    for index in range(histories):
        reference = Relevance(width, largest=largest, apart=True, odds=True)
        for row, action, verdict in zip(rows[index].tolist(), actions[index].tolist(), good[index].tolist(), strict=True):
            reference.judge(tuple(row), action, verdict)
        tallies = [reference.votes(tuple(rows[index, -1].tolist()), action) for action in range(4)]
        expected[index] = _reference_choice(tallies, index) if choose else tallies
    latest = np.empty_like(expected)

    workspace = RelevanceReplayWorkspace() if reuse else None

    def run() -> int:
        nonlocal latest
        latest = replay_histories(rows, actions, good, rows[:, -1], asked, action_count=4, largest=largest,
                                  odds=True, choice_seeds=seeds, workspace=workspace)
        return histories * steps

    def check() -> None:
        if not np.array_equal(latest, expected):
            raise RuntimeError("batched replay results differ from independent action histories")

    return run, check
