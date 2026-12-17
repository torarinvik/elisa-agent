"""Sampled admission on fresh retained cases (§43.7)."""

import math
import random
from collections.abc import Iterator
from pathlib import Path
from typing import cast

import pytest

from nca.effects import effect_scope, expert_scope
from nca.evidence import benchmark, evaluation
from nca.memory import MemoryBackend, MemoryRecord, record_store
from nca.objects import Attestation
from nca.retention.sampled import SampledGate, decision_level, required_cases

Memory = tuple[MemoryBackend, tuple[str, ...]]


@pytest.fixture
def memory(tmp_path: Path) -> Iterator[Memory]:
    store = record_store(tmp_path / "memory.sqlite", capacity_bytes=100000,
                        read_effect="read", write_effect="write")
    try:
        with effect_scope(frozenset({"read", "write"})), expert_scope(frozenset({"read", "write"})):
            refs = tuple(store.append(MemoryRecord("case", str(i).encode(), "source@1", float(i)))
                         for i in range(120))
            yield store, refs
    finally:
        store.close()


def retained(identity: str, refs: tuple[str, ...], bits: tuple[bool, ...]) -> Attestation:
    return evaluation(identity, benchmark(refs), bits, "lab", records=refs)


def gate(store: MemoryBackend, claims: tuple[Attestation, ...]) -> SampledGate:
    return SampledGate(store, claims, {"lab"}, tolerance=0.5, confidence=0.5, seed=7,
                       max_cases=1000)


@pytest.mark.parametrize("disable_native", [False, True])
def test_seeded_admission_order_survives_withdrawal_and_replay(
    monkeypatch: pytest.MonkeyPatch, disable_native: bool,
) -> None:
    if disable_native:
        monkeypatch.setenv("NCA_NATIVE", "0")
    # Admission orders references without opening a store or reading records.
    store = cast(MemoryBackend, object())
    refs = tuple(MemoryRecord("case", str(i).encode(), "source@1", float(i)).ref for i in range(120))
    stream = random.Random(7)
    sampled = gate(store, ())
    expected: list[tuple[str, str]] = []
    for keys in (refs[:40], refs[:40], refs[40:41], refs[41:], refs):
        claim = retained("route", keys, (True,) * len(keys))
        incoming = [(key, "1") for key in keys if (key, "1") not in expected]
        stream.shuffle(incoming)
        expected.extend(incoming)
        sampled.add((claim,))
        assert sampled._pools["route"] == expected
    sampled.withdraw(refs[::3])
    expected = [case for case in expected if case[0] not in refs[::3]]
    incoming = [(key, "1") for key in refs[::3]]
    stream.shuffle(incoming)
    sampled.add((retained("route", refs, (True,) * len(refs)),))
    assert sampled._pools["route"] == expected + incoming


def test_required_cases_preserves_minimal_sizes_on_ordinary_levels() -> None:
    """``NCA.zeroLoss_miss_exact``: ``log(1/α) ≤ -log(1-ε) m`` and no smaller ``m`` qualifies."""
    for tolerance in (0.01, 0.05, 0.2, 0.5, 0.9):
        for level in (1e-9, 1e-4, 0.01, 0.2, 0.9):
            cases = required_cases(tolerance, level)
            rate = -math.log1p(-tolerance)
            assert math.log(1 / level) <= rate * cases
            assert cases == 1 or math.log(1 / level) >= rate * (cases - 1) * (1 - 1e-12)
            assert (1 - tolerance) ** cases <= level


def test_decision_levels_never_exceed_the_budget() -> None:
    """``NCA.decisionLevel_total``."""
    for count in (1, 10, 1000):
        total = sum(decision_level(0.05, k) for k in range(count))
        assert total == pytest.approx(0.05 * (1 - 1 / (count + 1)))
        assert total < 0.05


def test_no_case_informs_two_decisions_even_after_refusal_or_error(memory: Memory) -> None:
    """``NCA.allocate_fresh``: drawn cases are retired whatever the outcome."""
    store, refs = memory
    sampled = gate(store, (retained("old", refs, (True,) * len(refs)),))
    seen: list[str] = []
    rejected = sampled.decide(["old"], lambda identity, record, baseline: baseline)
    assert not rejected.accepted and rejected.index == 0
    seen += rejected.routes[0].records

    def failing(identity: str, record: MemoryRecord, baseline: bool) -> bool:
        raise RuntimeError("evaluator failed")

    before = sampled.remaining("old")
    with pytest.raises(RuntimeError):
        sampled.decide(["old"], failing)
    assert sampled.remaining("old") < before
    while True:
        decision = sampled.decide(["old"], lambda identity, record, baseline: False)
        if decision.insufficient:
            break
        assert decision.accepted
        seen += decision.routes[0].records
    assert len(seen) == len(set(seen))


def test_insufficient_evidence_refuses_without_drawing_or_spending(memory: Memory) -> None:
    store, refs = memory
    sampled = gate(store, (retained("small", refs[:2], (True, True)),
                           retained("large", refs[2:], (True,) * 118)))
    called: list[str] = []

    def evaluate(identity: str, record: MemoryRecord, baseline: bool) -> bool:
        called.append(identity)
        return False

    refused = sampled.decide(["small", "large"], evaluate)
    assert refused.insufficient == ("small",) and refused.index is None
    assert not refused.accepted and called == []
    assert sampled.remaining("large") == 118
    assert sampled.decide(["large"], evaluate).index == 0


def test_losses_see_each_drawn_case_with_its_baseline(memory: Memory) -> None:
    store, refs = memory
    bits = tuple(i % 2 == 0 for i in range(len(refs)))
    sampled = gate(store, (retained("old", refs, bits),))
    seen: dict[bytes, bool] = {}

    def loss(identity: str, record: MemoryRecord, baseline: bool) -> bool:
        seen[record.payload] = baseline
        return baseline

    decision = sampled.decide(["old"], loss)
    drawn = {store.get(ref).payload for ref in decision.routes[0].records}
    assert seen.keys() == drawn
    assert all(baseline == (int(payload) % 2 == 0) for payload, baseline in seen.items())
    assert decision.routes[0].losses == sum(seen.values())
    assert not decision.accepted


def test_readding_withdrawn_evidence_never_recycles_a_draw(memory: Memory) -> None:
    store, refs = memory
    claims = (retained("old", refs[:60], (True,) * 60),)
    sampled = gate(store, claims)
    decision = sampled.decide(["old"], lambda identity, record, baseline: False)
    drawn = decision.routes[0].records
    unused = sampled.unused("old")
    assert sampled.withdraw(refs) == {"old": len(unused)}
    assert sampled.drawn("old") == ()
    sampled.add(claims)
    assert sampled.unused("old") == unused
    assert sampled.unused("old").isdisjoint(drawn)


def test_bound_admission_preserves_freshness_and_rechecks_trust(memory: Memory) -> None:
    store, refs = memory
    issuers = {"lab"}
    sampled = SampledGate(store, (), issuers, tolerance=0.5, confidence=0.5, seed=7, max_cases=100)
    claim = retained("old", refs[:60], (True,) * 60)
    admit = sampled.bind_add((claim,))
    records = claim.claim["records"]
    assert isinstance(records, list)
    records.clear()
    admit()
    assert sampled.remaining("old") == 60
    sampled.decide(["old"], lambda identity, record, baseline: False)
    unused = sampled.unused("old")
    sampled.withdraw(refs)
    issuers.clear()
    with pytest.raises(ValueError, match="trusted"):
        admit()
    assert sampled.remaining("old") == 0
    issuers.add("lab")
    admit()
    assert sampled.unused("old") == unused


def test_bound_admission_rechecks_new_conflicts(memory: Memory) -> None:
    store, refs = memory
    sampled = gate(store, ())
    admit = sampled.bind_add((retained("old", refs[:1], (True,)),))
    sampled.add((retained("old", refs[:1], (False,)),))
    with pytest.raises(ValueError, match="disagree"):
        admit()


def test_added_cases_queue_behind_the_cursor_and_conflicts_fail(memory: Memory) -> None:
    store, refs = memory
    sampled = gate(store, (retained("old", refs[:60], (True,) * 60),))
    first = sampled.decide(["old"], lambda identity, record, baseline: False)
    sampled.add((retained("old", refs[:90], (True,) * 90),))
    assert sampled.remaining("old") == 90 - len(first.routes[0].records)
    with pytest.raises(ValueError, match="disagree"):
        sampled.add((retained("old", refs[:1], (False,)),))
    assert sampled.decide([], lambda identity, record, baseline: baseline).accepted


@pytest.mark.parametrize("native", [False, True])
def test_sample_size_covers_extreme_binary64_levels_and_exact_ceiling(
        native: bool, monkeypatch: pytest.MonkeyPatch) -> None:
    import random
    import struct
    from decimal import Decimal, localcontext
    from fractions import Fraction
    from nca.native import load
    from nca.retention import sampled

    kernel = getattr(load("stats"), "negative_log_upper", None)
    if native and kernel is None:
        pytest.skip("native logarithm helper unavailable or disabled")
    monkeypatch.setattr(sampled, "_LOG_UPPER", kernel if native else None)
    levels = (math.nextafter(1.0, 0.0), 0.05, 1e-300, 1e-320, math.ulp(0.0))
    tolerances = (math.nextafter(1.0, 0.0), 0.05, 1e-320, math.ulp(0.0))
    pairs = [(tolerance, level) for tolerance in tolerances for level in levels]
    rng = random.Random(4127)
    for _ in range(128):
        values = [struct.unpack(">d", rng.randrange(1, 0x3ff0000000000000).to_bytes(8, "big"))[0]
                  for _ in range(2)]
        pairs.append((values[0], values[1]))
    with localcontext() as context:
        context.prec = 160
        for tolerance, level in pairs:
            cases = required_cases(tolerance, level)
            upper = kernel(level) if native and kernel is not None else math.nextafter(-math.log(level), math.inf)
            exact = -Decimal.from_float(level).ln()
            assert Decimal.from_float(upper) >= exact
            # log_upper_ceil_size: exact binary ratios avoid rounded products.
            rate = max(tolerance, math.nextafter(-math.log1p(-tolerance), 0.0))
            assert Fraction(rate) * cases >= Fraction(upper)
            assert Fraction(rate) * (cases - 1) < Fraction(upper)
            covered = Fraction(rate) * cases
            assert Decimal(covered.numerator) / Decimal(covered.denominator) >= exact


def test_extreme_positive_confidence_can_finish_actual_acquisition() -> None:
    from collections.abc import Hashable, Sequence
    from typing import Any
    from nca.abi import Contract, Module
    from nca.learning.discovery import fit_decoder
    from nca.retention.acquisition import CertifiedAcquirer

    def fit(contract: Contract, keys: Sequence[Hashable], labels: Sequence[Hashable]) -> Module:
        return fit_decoder(contract, keys, labels, cost=1.0)

    def sample(contract: Contract, count: int) -> list[tuple[Any, Any]]:
        return [(0, 0)] * count

    acquire = CertifiedAcquirer(fit, sample, train=1, tolerance=0.5, confidence=1e-320)
    assert acquire(Contract(("source",), "target")) is not None
    assert acquire.labels == 1 + required_cases(0.5, decision_level(1e-320, 0))


def test_decision_levels_never_round_above_the_exact_spending_share() -> None:
    from fractions import Fraction

    total = Fraction()
    for index in range(10000):
        level = decision_level(0.05, index)
        target = Fraction(0.05) / ((index + 1) * (index + 2))
        assert Fraction(level) <= target
        assert Fraction(math.nextafter(level, math.inf)) > target
        total += Fraction(level)
    assert total <= Fraction(0.05)  # rounded_decision_budget
    # The exact denominator exceeds binary64 range, but its quotient does not.
    index = 10**155
    level = decision_level(0.05, index)
    target = Fraction(0.05) / ((index + 1) * (index + 2))
    assert 0 < Fraction(level) <= target
    assert Fraction(math.nextafter(level, math.inf)) > target
    for index in (0, 4, 1000, 10**200):
        target = Fraction(4 * math.ulp(0.0)) / ((index + 1) * (index + 2))
        if target < Fraction(math.ulp(0.0)):
            with pytest.raises(ValueError, match="underflow"):
                decision_level(4 * math.ulp(0.0), index)
        else:
            assert Fraction(decision_level(4 * math.ulp(0.0), index)) <= target


@pytest.mark.parametrize("index", [-1, True, False, 1.5, "1", None])
def test_decision_indices_must_be_nonnegative_integers(index: object) -> None:
    with pytest.raises(ValueError, match="index"):
        decision_level(0.05, cast(int, index))


def test_sampled_routes_use_conservative_family_allocation(
        memory: Memory, monkeypatch: pytest.MonkeyPatch) -> None:
    from fractions import Fraction
    from nca.retention import sampled as module
    from nca.stats import family_audit_alpha

    store, refs = memory
    claims = tuple(retained(str(i), refs[40*i:40*(i+1)], (True,) * 40) for i in range(3))
    instance = SampledGate(store, claims, {"lab"}, tolerance=0.5, confidence=0.05,
                           seed=7, max_cases=1000)
    seen: list[float] = []
    original = module.required_cases

    def capture(tolerance: float, level: float) -> int:
        seen.append(level)
        return original(tolerance, level)

    monkeypatch.setattr(module, "required_cases", capture)
    for index in range(2):
        assert instance.decide(["0", "1", "2"], lambda identity, record, baseline: False).accepted
        exact = Fraction(0.05) / ((index + 1) * (index + 2))
        assert 3 * Fraction(seen[index]) <= exact
        assert seen[index] == family_audit_alpha(decision_level(0.05, index), 3)
    assert seen[1] < decision_level(0.05, 1) / 3  # Raw division rounds this witness upward.


def test_exact_subnormal_stage_share_is_not_discarded() -> None:
    from collections.abc import Hashable, Sequence
    from typing import Any
    from nca.abi import Contract, Module
    from nca.learning.discovery import fit_decoder
    from nca.retention.acquisition import CertifiedAcquirer

    def fit(contract: Contract, keys: Sequence[Hashable], labels: Sequence[Hashable]) -> Module:
        return fit_decoder(contract, keys, labels, cost=1.0)

    def sample(contract: Contract, count: int) -> list[tuple[Any, Any]]:
        return [(0, 0)] * count

    acquire = CertifiedAcquirer(fit, sample, train=2, stages=(1, 2), tolerance=0.5,
                                 confidence=4 * math.ulp(0.0))
    assert acquire(Contract(("source",), "target")) is not None
    assert acquire.labels == 1 + required_cases(0.5, math.ulp(0.0))


def test_admission_budget_counts_live_pairs_across_calls(memory: Memory) -> None:
    store, refs = memory
    first = retained("a", refs[:2], (True, True))
    second = retained("b", refs[:1], (False,))
    sampled = SampledGate(store, (first,), {"lab"}, tolerance=0.5, confidence=0.5, seed=7, max_cases=2)
    sampled.add((first,))
    admit = sampled.bind_add((second,))
    with pytest.raises(ValueError, match="case budget"):
        admit()
    assert sampled.identities == ("a",)
    sampled.withdraw(refs[:1])
    admit()
    assert sampled.remaining("a") == sampled.remaining("b") == 1


def test_pool_admission_rejects_late_conflict_without_changing_draws(memory: Memory) -> None:
    store, refs = memory
    first = retained("a", refs[:1], (True,))
    other = retained("b", refs[:20], (True,) * 20)
    conflict = retained("a", refs[:1], (False,))
    sampled = gate(store, (first,))
    control = gate(store, (first,))
    with pytest.raises(ValueError, match="disagree"):
        sampled.add((other, conflict))
    assert sampled.identities == control.identities
    for current in (sampled, control):
        current.add((other,))
        current.decide(["b"], lambda *_: False)
    assert sampled.drawn("b") == control.drawn("b")
