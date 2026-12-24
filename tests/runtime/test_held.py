"""Settings and methods that a native kernel would not hear of are refused, not ignored."""

import copy
import io
import json
import os
import pickle
from collections.abc import Callable, Hashable
from pathlib import Path
from typing import Any

import pytest
import torch

from nca.asking import Askings, Sureness
from nca.cache import ResultCache
from nca.exploring import Counts, Exploring, Hypotheses, Weighing
from nca.held import Held, Reported, check_methods
from nca.learning.gaze import Gaze
from nca.learning.inquiry import Inquiry
from nca.learning.relevance import Relevance
from nca.learning.signs import Signed
from nca.memory import WorkingMemory
from nca.memory.channels import Store
from nca.memory.keeping import Guarded
from nca.planner.agency import Plans
from nca.planner.branching import Branching
from nca.retention.history import AcquisitionHistory

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")


class Counted(Held, settled=("limit",), decided=("weight", "former")):
    def __init__(self, limit: int) -> None:
        self.limit, self.uses = limit, 0

    def weight(self) -> int:
        return self.limit


class Read(Counted):
    """Adds a method and replaces none."""

    def twice(self) -> int:
        return 2 * self.weight()


def test_a_settled_field_and_a_decided_method_are_given_once() -> None:
    counted = Read(3)
    counted.uses += 1
    assert (counted.uses, counted.twice()) == (1, 6)
    with pytest.raises(AttributeError, match="limit of Read is settled"):
        counted.limit = 4
    for name in ("weight", "former"):
        with pytest.raises(AttributeError, match=f"{name} of Read is worked out in the kernel"):
            setattr(counted, name, lambda: 5)
    assert counted.twice() == 6
    for other in (copy.copy(counted), pickle.loads(pickle.dumps(counted))):
        assert (other.limit, other.uses, other.twice()) == (3, 1, 6)


def test_a_subclass_that_replaces_a_decided_method_says_so() -> None:
    with pytest.raises(TypeError, match="Heavier replaces weight"):
        type("Heavier", (Counted,), {"weight": lambda self: 9})
    # A class that comes before in the order of the bases replaces the method as well.
    mixed = type("Mixed", (), {"weight": lambda self: 9})
    with pytest.raises(TypeError, match="Both replaces weight"):
        type("Both", (mixed, Counted), {})

    class Anew(Counted, decided=("weight",)):
        def weight(self) -> int:
            return 2 * self.limit

    assert Anew(3).weight() == 6
    with pytest.raises(TypeError, match="Later replaces weight"):
        type("Later", (Anew,), {"weight": lambda self: 9})


def test_a_kernel_refuses_an_object_whose_own_methods_it_would_not_ask() -> None:
    plain, other = Counts(), Counts()
    check_methods(plain, Counts, "note", "seldom")
    other.seldom = lambda name: 1.0  # type: ignore[method-assign]
    with pytest.raises(TypeError, match="Counts replaces seldom of Counts"):
        check_methods(other, Counts, "note", "seldom")


def _signed() -> Signed[str]:
    return Signed(lambda case: (), lambda case: (), hold=0.5)


SETTINGS: list[tuple[Callable[[], object], dict[str, Any]]] = [
    (lambda: ResultCache(limit=2), {"limit": 9, "check_rate": 1.0}),
    (lambda: Exploring(Weighing(), {}, rate=0.1, cap=1.0), {"rate": 1.0, "cap": 9.0, "floor": 0.5, "pace": 1.0}),
    (lambda: Sureness(), {"shrink": 9.0, "errors": 9.0}),
    (lambda: Relevance(2, largest=1), {"largest": 2, "keep": 0.5, "always": (0,)}),
    (lambda: Inquiry(("one", "two"), lambda situation, probe: situation[probe], largest=1), {"probes": (), "limit": 1, "price": 2.0}),
    (lambda: Gaze((4, 4), 8, reach=2), {"reach": 3, "shape": (2, 2)}),
    (lambda: Guarded(Counting()), {"window": 1, "rules": ()}),
    (lambda: WorkingMemory({"seen": 2}), {"capacities": {}, "store": None}),
    (lambda: Plans((0, 1), lambda state, action: {state: 1.0}, lambda state: 0.0), {"model": None, "value": None, "actions": ()}),
    (lambda: Branching((0, 1), lambda belief, action, chance: (belief, 0, 0.0), lambda belief: 0.0, budget=5), {"budget": 50, "step": None, "leaf": None}),
]


class Counting:
    """A rule of what to keep that foretells nothing."""

    def foretell(self, step: int, keys: Any, uses: Any) -> list[float]:
        return [0.0] * len(keys)

    def seen(self, step: int, reads: Any) -> None:
        pass


@pytest.mark.parametrize(("make", "values"), SETTINGS)
def test_settings_that_the_kernel_took_at_the_start_are_not_changed_in_silence(make: Callable[[], object], values: dict[str, Any]
                                                                                ) -> None:
    given = make()
    for name, value in values.items():
        before = getattr(given, name)
        with pytest.raises(AttributeError):
            setattr(given, name, value)
        assert getattr(given, name) == before


@pytest.mark.parametrize(("kind", "name"), [(Weighing, "worth"), (Weighing, "permitted"), (Exploring, "propose"), (Hypotheses, "open"),
                                            (Askings, "band"), (Signed, "share"), (Plans, "worth_of"), (Relevance, "votes")])
def test_another_method_that_the_kernel_would_not_ask_for_is_refused(kind: type, name: str) -> None:
    with pytest.raises(TypeError, match=f"Own replaces {name}"):
        type("Own", (kind,), {name: lambda self, *given: None})


def test_what_a_kernel_reports_is_read_and_not_written() -> None:
    cache, memory, counts = ResultCache(), WorkingMemory({"seen": 2}), Counts()
    counts.note("one")
    with pytest.raises(AttributeError):
        cache.stats.hits = 0  # type: ignore[misc]
    with pytest.raises(AttributeError):
        memory.paging.misses = 0  # type: ignore[misc]
    reported: list[Any] = [cache.checks, memory.capacities, counts.times, counts.last, _signed().part, _signed().kinds,
                           Gaze((4, 4), 8, reach=2).known, Exploring(Weighing(), {}, rate=0.1, cap=1.0).trust]
    for found in reported:
        with pytest.raises(TypeError):
            found["one"] = 5
    assert counts.times == {"one": 1} and memory.capacities == {"seen": 2}
    assert isinstance(Gaze((4, 4), 8, reach=2).ignored, frozenset)


def test_a_report_is_saved_and_copied_like_any_dictionary() -> None:
    report = Reported({"one": [1], "two": [2]})
    changes: list[Callable[[], object]] = [report.clear, report.popitem, lambda: report.pop("one"), lambda: report.update(one=3),
                                           lambda: report.setdefault("three", 3), lambda: report.__delitem__("one"),
                                           lambda: report.__ior__({"one": 3})]
    for change in changes:
        with pytest.raises(TypeError, match="change a copy"):
            change()
    kept = io.BytesIO()
    torch.save(report, kept)
    kept.seek(0)
    copies: list[dict[str, list[int]]] = [dict(report), report.copy(), copy.copy(report), copy.deepcopy(report), report | {},
                                          pickle.loads(pickle.dumps(report)), json.loads(json.dumps(report)),
                                          torch.load(kept, weights_only=True)]
    for other in copies:
        assert other == report
        other["one"] = [3]
        assert report["one"] == [1]
    copy.deepcopy(report)["two"].append(3)
    assert report["two"] == [2]


def test_a_store_with_reads_or_writes_of_its_own_is_refused_where_they_would_not_be_asked(tmp_path: Path) -> None:
    class Logged(Store):
        """Tells its caller of each read and write."""

        def read(self, channel: str, first: int, last: int | None = None) -> list[tuple[int, bytes]]:
            told.append(channel)
            return super().read(channel, first, last)

    told: list[Hashable] = []
    store = Logged(tmp_path / "logged", capacity_bytes=1 << 20)
    Hypotheses(store)
    assert told == ["hypotheses"]
    with pytest.raises(TypeError, match="Logged replaces read of Store"):
        WorkingMemory({"seen": 2}, store=store)
    records = store.records(read_effect="read", write_effect="write")
    records.scan = lambda **asked: []  # type: ignore[method-assign]
    with pytest.raises(TypeError, match="replaces scan of IndexedRecords"):
        AcquisitionHistory(records, context="one", type_id="kept.v1", producer="test", entries=1)
    store.close()
