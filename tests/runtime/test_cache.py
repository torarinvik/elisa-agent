"""Results of pure, identified experts reused by content (§28.5)."""

from random import Random
from typing import Any

import numpy as np
import pytest
import results_reference
import torch

from nca.abi import Choice, Contract, Manifest, Message, Request
from nca.cache import CacheStats, Checks, ResultCache, value_digest
from nca.planner import Apply, Given
from nca.runtime import BudgetExceeded, execute
from nca.workspace import Workspace


def test_digests_identify_values_by_content() -> None:
    assert value_digest((1, "a", None)) == value_digest([1, "a", None])
    assert value_digest({"b": 1, "a": 2}) == value_digest({"a": 2, "b": 1})
    assert value_digest(1) != value_digest(1.0) != value_digest(True)
    assert value_digest("1") != value_digest(1)
    assert value_digest(["ab"]) != value_digest(["a", "b"])
    assert value_digest(Choice(0, 3)) != value_digest(Choice(1, 3))
    array = np.arange(6, dtype=np.float32).reshape(2, 3)
    assert value_digest(array) == value_digest(array.copy())
    assert value_digest(array) != value_digest(array.reshape(3, 2))
    assert value_digest(array) != value_digest(array.astype(np.float64))
    assert value_digest(array.T) == value_digest(np.ascontiguousarray(array.T))
    assert value_digest(torch.from_numpy(array)) == value_digest(array)


@pytest.mark.parametrize("value", [float("nan"), {1: 2}, object(), np.array([object()]),
                                   [1, object()]])
def test_values_without_a_canonical_encoding_have_no_digest(value: Any) -> None:
    assert value_digest(value) is None


def test_cache_evicts_the_least_recently_used_entry() -> None:
    cache = ResultCache(limit=2)
    first, second, third = (("expert", (value_digest(number),)) for number in range(3))
    cache.store(first, 1)
    cache.store(second, 2)
    assert cache.lookup(first) == (True, 1)
    cache.store(third, 3)
    assert cache.lookup(second) == (False, None)
    assert len(cache) == 2 and cache.stats == CacheStats(hits=1, misses=1, stored=3)


@pytest.mark.parametrize("seed", range(60))
def test_results_are_kept_as_the_reference_keeps_them(seed: int) -> None:
    random = Random(seed)
    limit = random.choice((None, 0, 1, 3, 8))
    refuted = random.sample("abcd", random.randint(0, 1))
    cache, reference = ResultCache(limit, refuted=refuted), results_reference.ResultCache(limit, refuted)
    digests = [value_digest(number) or "" for number in range(4)]
    for step in range(400):
        key = random.choice(("a", "b", "c", "é" * 9)), tuple(random.choices(digests, k=random.randint(0, 2)))
        match random.random():
            case draw if draw < .5:
                assert cache.lookup(key) == reference.lookup(key)
            case draw if draw < .98:
                cache.store(key, step)
                reference.store(key, step)
            case draw:
                alike = draw < .99
                assert cache.check(key, 1, 1 if alike else 2) == reference.check(key, alike)
        assert len(cache) == len(reference)
    assert (cache.stats, cache.checks, cache.refuted) == (reference.stats, reference.checks, reference.refuted)
    assert all(cache.refutes(expert) == (expert in reference.refuted) for expert in ("a", "b", "c", "é" * 9, "never"))


def test_the_share_of_results_checked_is_the_rate_and_follows_the_seed() -> None:
    draws = [[cache.sample() for _ in range(20000)] for cache in (ResultCache(check_rate=.3, seed=seed) for seed in (1, 1, 2))]
    assert draws[0] == draws[1] != draws[2] and abs(sum(draws[0]) / 20000 - .3) < .015
    assert not any(ResultCache().sample() for _ in range(100)) and all(ResultCache(check_rate=1.0).sample() for _ in range(100))
    for rate in (-.1, 1.1, float("nan")):
        with pytest.raises(ValueError):
            ResultCache(check_rate=rate)


class Counting:
    def __init__(self, effects: frozenset[str] | None = frozenset(),
                 identity: str | None = "sha256:square", request: bool = False) -> None:
        self.manifest = Manifest("square", "1.0.0", Contract(("int",), "int"), cost=2.0,
                                 effects=effects)
        self.identity = identity
        self.request = request
        self.calls = 0

    def invoke(self, value: int) -> Any:
        self.calls += 1
        return Request("int", (("int", value),), value) if self.request else value * value


class Square:
    manifest = Manifest("square-root", "1.0.0", Contract(("int",), "int"), cost=1.0,
                        effects=frozenset())

    def invoke(self, value: int) -> int:
        return value * value


class Kernel:
    def resolve(self, request: Request, chain: tuple[str, ...]) -> Apply:
        return Apply(Square(), (Given("int"),))


def run(module: Counting, value: Any, cache: ResultCache, budget: int = 10,
        workspace: Workspace | None = None) -> Any:
    route = Apply(module, (Given("int"),))
    return execute(route, [Message("int", value, "input")],
                   workspace if workspace is not None else Workspace(), budget,
                   Kernel(), cache=cache).payload


def test_a_hit_skips_the_invocation_and_charges_nothing() -> None:
    module, cache, workspace = Counting(), ResultCache(), Workspace()
    assert run(module, 7, cache, workspace=workspace) == 49
    assert run(module, 7, cache, budget=0, workspace=workspace) == 49
    assert module.calls == 1 and workspace.spent == 2.0
    assert run(module, 8, cache) == 64 and module.calls == 2
    with pytest.raises(BudgetExceeded):
        run(module, 9, cache, budget=0)


@pytest.mark.parametrize("module", [Counting(effects=None), Counting(effects=frozenset({"io"})),
                                    Counting(identity=None)],
                         ids=["undeclared", "effectful", "unidentified"])
def test_only_pure_identified_experts_are_cached(module: Counting) -> None:
    cache = ResultCache()
    run(module, 3, cache)
    run(module, 3, cache)
    assert module.calls == 2 and len(cache) == 0


def test_inputs_without_digests_and_results_from_requests_are_not_cached() -> None:
    module, cache = Counting(), ResultCache()
    run(module, float("nan"), cache)
    assert len(cache) == 0
    asking = Counting(request=True)
    assert run(asking, 4, cache) == 16
    assert run(asking, 4, cache) == 16
    assert asking.calls == 2 and len(cache) == 0


class Drifting(Counting):
    """Claims purity but answers differently after its first call."""

    def invoke(self, value: int) -> Any:
        self.calls += 1
        return value * value + (self.calls > 1)


def test_spot_checks_refute_a_false_purity_claim() -> None:
    module, cache = Drifting(), ResultCache(check_rate=1.0)
    assert run(module, 3, cache) == 9
    assert run(module, 3, cache) == 10  # Checked: recomputed, refuted, fresh value used.
    assert cache.refuted == {module.identity} and len(cache) == 0
    assert cache.checks[module.identity] == Checks(1, 1)
    run(module, 3, cache)
    assert module.calls == 3 and len(cache) == 0


def test_honest_experts_pass_spot_checks_at_the_sampled_rate() -> None:
    module, cache = Counting(), ResultCache(check_rate=0.25, seed=1)
    for _ in range(401):
        assert run(module, 5, cache) == 25
    checked = cache.checks[module.identity]
    assert checked.mismatches == 0 and 70 <= checked.checked <= 130
    assert module.calls == 1 + checked.checked


def test_purity_attestations_carry_refutations_under_trust() -> None:
    from nca.evidence import purity, refuted
    from nca.objects import Primitive, Store

    store = Store()
    ref = store.put(Primitive(Counting().manifest, "builtins:object"))
    store.put(purity(ref, Checks(10, 1), "lab"))
    assert refuted(store, ref, {"lab"}) and not refuted(store, ref, {"other"})
    cache = ResultCache(refuted={ref})
    cache.store((ref, ()), 1)
    assert cache.lookup((ref, ())) == (False, None)


def test_disabled_optional_services_do_not_inspect_their_metadata() -> None:
    from nca.runtime import RiskLedger

    class OptionalMetadata:
        manifest = Manifest("example.optional", "1", Contract(("item",), "item"), effects=frozenset())

        @property
        def identity(self) -> str:
            raise AssertionError("cache metadata read")

        @property
        def risk(self) -> Any:
            raise AssertionError("risk metadata read")

        def invoke(self, value: Any) -> Any:
            return value

    route = Apply(OptionalMetadata(), (Given("item", 0),))
    inputs = (Message("item", "payload", "input"),)
    workspace = Workspace()
    answer = execute(route, inputs, workspace, 1)
    assert answer.payload == "payload" and answer.parents == (inputs[0].message_id,)
    assert workspace.messages() == [inputs[0], answer]
    with pytest.raises(AssertionError, match="cache metadata"):
        execute(route, inputs, Workspace(), 1, cache=ResultCache())
    with pytest.raises(AssertionError, match="risk metadata"):
        execute(route, inputs, Workspace(), 1, ledger=RiskLedger())
    workspace = Workspace()
    with pytest.raises(BudgetExceeded):
        execute(route, inputs, workspace, 0)
    assert workspace.messages() == []
