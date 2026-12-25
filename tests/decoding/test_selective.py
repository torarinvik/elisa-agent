from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
import math
import random
from typing import Any

import ladder_reference
import numpy as np
import pytest

torch = pytest.importorskip("torch")

from nca import ladder as ladder_module
from nca.buffers import given
from nca.abi import NOTHING, Contract, Demand, Manifest, SequenceDemand
from nca.ladder import Rung, SecondLook, allocate_risk, ladder, refine
from nca.planner import plan_stable
from nca.selective import build_ladders, solve
from torch_readings import asked, tensor


@dataclass
class Constant:
    """An expert whose output distribution ignores its input."""

    manifest: Manifest
    output: tuple[float, ...]

    def invoke(self, value: Any) -> tuple[float, ...]:
        return self.output


def constant(module_id: str, output: tuple[float, ...], cost: float,
             contract: Contract = Contract(("x",), "dist")) -> Constant:
    return Constant(Manifest(module_id, "1.0.0", contract, cost=cost), output)


def fitted(logits: Any, labels: Any, entries: Any = None) -> float:
    """The temperature for labels that name entries, which are all classes unless given."""
    entries = tuple((i,) for i in range(logits.shape[1])) if entries is None else entries
    spoken = torch.tensor([entries[label][0] for label in labels.tolist()])
    return Rung(None, held_out=(logits, spoken)).temperature(entries)


def held(rung: Any) -> Any:
    """Everything that calibration left in a rung."""
    logits, labels = rung.held_out
    return dict(rung.temperatures), logits.tolist(), labels.tolist()


def test_decision_key_reuses_immutable_tuples_but_copies_mutable_groups() -> None:
    from nca.ladder import decision_key

    immutable = ((0, 1), 2, (3, 4))
    assert decision_key(immutable) is immutable
    group = [0, 1]
    mutable = (group, 2)
    before = decision_key(mutable)
    group.append(3)
    assert before == ((0, 1), 2)
    assert decision_key(mutable) == ((0, 1, 3), 2)


def test_ladder_orders_experts_by_cost_and_refines_until_target() -> None:
    sure = constant("sure", (0.001, 0.999), 10.0)
    unsure = constant("unsure", (0.4, 0.6), 1.0)
    other = constant("other", (0.5, 0.5), 0.1, Contract(("y",), "dist"))
    rungs = ladder([sure, other, unsure], Contract(("x",), "dist"))
    assert [r.module for r in rungs] == [unsure, sure]

    result = refine([0, 0, 0], [rungs] * 3, delta=0.01)
    assert not result.abstained and result.bound <= 0.01
    assert result.cost == pytest.approx(3 * 1.0 + 3 * 10.0)
    assert refine([0, 0], [rungs[:1]] * 2, delta=0.01).abstained


def test_a_method_set_on_a_rung_is_asked_where_a_decision_is_fixed() -> None:
    bottom, top = Rung(constant("bottom", (0.4, 0.6), 1.0)), Rung(constant("top", (0.001, 0.999), 1.0))
    plain = refine([None], [[bottom, top]], 0.1)
    asked: list[Any] = []

    def risk(log: Any, classes: Any = None, *, reading: Any = None) -> float:
        asked.append(classes)
        return 0.0

    bottom.risk = risk  # type: ignore[method-assign, assignment]
    assert (plain.cost, refine([None], [[bottom, top]], 0.1).cost) == (2.0, 1.0) and asked
    with pytest.raises(AttributeError, match="temperature of Rung"):
        bottom.temperature = lambda classes=None: 1.0  # type: ignore[method-assign, assignment]


def test_the_risk_goes_by_a_reading_of_the_rungs_own() -> None:
    class Contrary(Rung):
        def reading(self, log: Any) -> torch.Tensor:
            return tensor(super().reading(log)).flip(-1)

    plain, contrary = Rung(constant("one", (0.1, 0.9), 1.0)), Contrary(constant("one", (0.1, 0.9), 1.0))
    seen = asked(plain.observe, None)
    assert (plain.risk(seen), contrary.risk(seen)) == pytest.approx((0.1, 0.9))
    assert torch.stack((asked(plain.risk_batch, seen[None]), asked(contrary.risk_batch, seen[None]))).flatten().tolist() == pytest.approx([0.1, 0.9])


def test_largest_charge_can_spend_more_than_a_feasible_alternative() -> None:
    from nca.ladder import charge_per_cost

    a0 = Rung(constant("a0", (0.4, 0.6), 1.0))
    a1 = Rung(constant("a1", (0.001, 0.999), 100.0))
    b0 = Rung(constant("b0", (0.3, 0.7), 1.0))
    b1 = Rung(constant("b1", (0.001, 0.999), 1.0))
    result = refine([0, 0], [[a0, a1], [b0, b1]], 0.41)
    assert not result.abstained and result.cost == 102.0
    alternative_bound = a0.risk(asked(a0.observe, 0)) + b1.risk(asked(b1.observe, 0))
    assert alternative_bound < 0.41
    assert a0.cost + b0.cost + b1.cost == 3.0
    cost_aware = refine([0, 0], [[a0, a1], [b0, b1]], 0.41, priority=charge_per_cost)
    assert not cost_aware.abstained and cost_aware.cost == 3.0
    assert cost_aware.bound == pytest.approx(alternative_bound)


def test_climb_priorities_are_generic_and_validate_scores() -> None:
    from nca.ladder import charge_per_cost

    assert charge_per_cost(0, 0.1, 0.0) == math.inf
    for cost in (-1.0, math.inf, math.nan):
        with pytest.raises(ValueError, match="cost"):
            charge_per_cost(0, 0.1, cost)
    bottom = Rung(constant("bottom", (0.4, 0.6), 1.0))
    top = Rung(constant("top", (0.01, 0.99), 2.0))
    with pytest.raises(ValueError, match="priority"):
        refine([0], [[bottom, top]], 0.1, priority=lambda *_: math.nan)
    indices: list[int] = []
    def custom(index: int, charge: float, cost: float) -> float:
        indices.append(index)
        return float(index)
    result = refine([0, 0], [[bottom, top]] * 2, 0.5, priority=custom)
    assert result.cost == 4.0 and indices == [0, 1]


def test_cost_aware_priority_resolves_rounded_ratio_ties() -> None:
    from nca.ladder import _cost_aware_choice, _ratio_greater, charge_per_cost

    bottom = Rung(constant("bottom", (0.4, 0.6), 1.0))

    def select(charges: list[float], costs: list[float]) -> int:
        ladders = [[bottom, Rung(constant(f"top-{i}", (0.1, 0.9), cost))]
                   for i, cost in enumerate(costs)]
        return _cost_aware_choice(list(range(len(costs))), dict(enumerate(charges)),
                                  ladders, [0] * len(costs))

    assert select([0.2, 0.4], [5e-324, 5e-324]) == 1  # Both divide to infinity.
    assert select([1e-200, 1e-100], [1e300, 1e300]) == 1  # Both divide to zero.
    assert select([0.25, 0.5], [0.5, 1.0]) == 0  # Exact ties stay stable.
    assert select([0.4, 0.0], [5e-324, 0.0]) == 1  # Free beats an overflow.
    with pytest.raises(ValueError, match="cost"):
        select([0.4, 0.0], [0.0, -1.0])
    first = Rung(constant("first", (0.2, 0.8), 1.0))
    second = Rung(constant("second", (0.4, 0.6), 1.0))
    top = Rung(constant("top", (0.001, 0.999), 5e-324))
    result = refine([0, 0], [[first, top], [second, top]], 0.3,
                    priority=charge_per_cost)
    assert not result.abstained
    assert result.readings[0][0] == pytest.approx(0.2)
    assert result.readings[1][0] == pytest.approx(0.001)
    rng = random.Random(413)
    for _ in range(200):
        a, b, c, d = [math.ldexp(rng.uniform(0.5, 1.0), rng.randint(-1070, 1023))
                      for _ in range(4)]
        assert _ratio_greater(a, b, c, d) == (Fraction(a) / Fraction(b) >
                                               Fraction(c) / Fraction(d))


def test_cost_aware_priority_can_also_spend_more() -> None:
    from nca.ladder import charge_per_cost

    a0 = Rung(constant("a0", (0.4, 0.6), 1.0))
    a1 = Rung(constant("a1", (0.001, 0.999), 2.0))
    b0 = Rung(constant("b0", (0.3, 0.7), 1.0))
    b1 = Rung(constant("b1", (0.29, 0.71), 1.0))
    ladders = [[a0, a1], [b0, b1]]
    assert refine([0, 0], ladders, 0.41).cost == 4.0
    assert refine([0, 0], ladders, 0.41, priority=charge_per_cost).cost == 5.0


def test_second_look_averages_views_and_costs_more() -> None:
    @dataclass
    class Echo:
        manifest: Manifest

        def invoke(self, value: float) -> tuple[float, ...]:
            return (value, 1.0 - value)

    base = Echo(Manifest("echo", "1.0.0", Contract(("x",), "dist"), cost=2.0))
    look = SecondLook(base, lambda v: [0.0, 1.0], count=2)
    assert look.manifest.contract == base.manifest.contract
    assert look.manifest.cost == pytest.approx(6.0)
    assert look.invoke(0.5) == pytest.approx((0.5, 0.5))


def test_calibration_fits_temperature() -> None:
    overconfident = constant("over", (0.01, 0.99), 1.0)
    rung = Rung(overconfident)
    labels = torch.tensor([1] * 7 + [0] * 3)
    rung.calibrate([0] * 10, labels)
    assert rung.temperature() > 1.0
    assert asked(rung.reading, asked(rung.observe, 0))[1].item() == pytest.approx(0.7, abs=0.02)


@pytest.mark.parametrize("dtype", [torch.uint8, torch.uint64, torch.int8, torch.int64])
def test_batched_integer_readings_shift_each_row(dtype: Any) -> None:
    maximum = torch.iinfo(dtype).max
    logits = torch.tensor([[[maximum, maximum - 1], [0, 1]],
                           [[1, 0], [maximum - 1, maximum]]], dtype=dtype)
    scores = torch.tensor([[[0.0, -1.0], [0.0, 1.0]],
                           [[1.0, 0.0], [-1.0, 0.0]]], dtype=torch.float64)
    rung = Rung(None)
    assert torch.allclose(asked(rung.reading, logits).double(), scores.softmax(dim=-1), atol=1e-7)
    assert torch.allclose(asked(rung.log_distribution, logits), scores.log_softmax(dim=-1), atol=1e-7)


@pytest.mark.parametrize("dtype", [torch.int64, torch.uint64])
def test_integer_logits_are_shifted_by_their_exact_differences(dtype: torch.dtype) -> None:
    from nca.ladder import _logs

    rng = np.random.default_rng(182)
    low, high = (0, 2**64) if dtype == torch.uint64 else (-(2**63), 2**63)
    values = rng.integers(low, high, size=(30, 13), dtype=np.uint64 if dtype == torch.uint64 else np.int64)
    expected = np.array([[float(int(value) - max(map(int, row))) for value in row] for row in values])
    found = _logs(given(values), None)
    assert np.allclose(np.reshape(found, values.shape), expected, rtol=3e-16, atol=0.0)


def test_batched_float_readings_shift_each_row_and_validate_mass() -> None:
    rung = Rung(None)
    logits = torch.tensor([[1e308, 1e308], [-1e308, -1e308]], dtype=torch.float64)
    expected = torch.full((2, 2), 0.5, dtype=torch.float64)
    assert torch.equal(asked(rung.reading, logits), expected)
    assert torch.allclose(asked(rung.log_distribution, logits), expected.log())
    rung.temperatures[None] = 1e308
    logits = torch.tensor([[1e308, -1e308], [-1e308, 1e308]], dtype=torch.float64)
    expected = torch.tensor([[1.0, -1.0], [-1.0, 1.0]], dtype=torch.float64).softmax(dim=-1)
    assert torch.allclose(asked(rung.reading, logits), expected)
    invalid = torch.tensor([[0.0, 1.0], [-math.inf, -math.inf]], dtype=torch.float64)
    with pytest.raises(ValueError, match="positive mass"):
        asked(rung.reading, invalid)


def test_batched_float_scaling_matches_individual_rows() -> None:
    logits = torch.tensor([[1e308, -1e308], [-1e308, -1e308], [0.0, -math.inf]], dtype=torch.float64)
    rung = Rung(None)
    rung.temperatures[None] = 1e308
    expected = torch.stack([asked(rung.reading, row) for row in logits])
    assert torch.allclose(asked(rung.reading, logits), expected)
    for values in ([[0.0, math.nan], [1.0, 2.0]],
                   [[0.0, math.inf], [1.0, 2.0]],
                   [[0.0, 1.0], [-math.inf, -math.inf]]):
        with pytest.raises(ValueError, match="positive mass"):
            asked(rung.reading, torch.tensor(values, dtype=torch.float64))


def test_batched_float_readings_match_the_reference() -> None:
    logits = torch.tensor(np.random.default_rng(19).normal(size=(8, 4, 7)), dtype=torch.float64)
    rung, reference = Rung(None), ladder_reference.Rung(None)
    for temperature in (0.1, 1.0, 100.0):
        rung.temperatures[None] = reference.temperatures[None] = temperature
        assert torch.allclose(asked(rung.reading, logits), reference.reading(logits), rtol=1e-13, atol=1e-15)
        assert torch.allclose(asked(rung.log_distribution, logits), reference.log_distribution(logits), rtol=1e-13, atol=1e-15)


def test_batched_readings_preserve_gradients() -> None:
    logits = torch.tensor([[0.3, -0.2], [-1.0, 2.0]], dtype=torch.float64, requires_grad=True)
    actual = asked(Rung(None).reading, logits)[:, 0].sum()
    actual.backward()
    expected = logits.detach().clone().requires_grad_()
    expected.softmax(dim=-1)[:, 0].sum().backward()
    assert logits.grad is not None and expected.grad is not None
    assert torch.allclose(logits.grad, expected.grad)


def test_decision_risk_rejects_batched_logits() -> None:
    logits = torch.zeros((2, 2), dtype=torch.float64)
    rung = Rung(None)
    assert asked(rung.reading, logits).shape == (2, 2)
    assert asked(rung.distribution, logits).shape == (2, 2)
    assert asked(rung.log_distribution, logits).shape == (2, 2)
    with pytest.raises(ValueError, match="one-dimensional"):
        rung.risk(logits)


@pytest.mark.parametrize("dtype", [torch.float16, torch.float32, torch.float64, torch.int64, torch.uint64])
def test_batched_risk_matches_individual_calls(dtype: torch.dtype) -> None:
    maximum = torch.iinfo(dtype).max if not dtype.is_floating_point else 10
    logits = torch.tensor([[[maximum, maximum - 1, 0, 1], [0, 1, 2, maximum]],
                           [[1, 0, 4, 3], [3, 4, 5, 0]]], dtype=dtype)
    rung = Rung(None)
    for decision in (None, ((0, 2), (1,))):
        actual = asked(rung.risk_batch, logits, decision)
        expected = torch.tensor([[rung.risk(row, decision) for row in batch] for batch in logits],
                                dtype=torch.float64)
        assert actual.shape == (2, 2) and actual.dtype == torch.float64
        tolerance = 1e-3 if dtype == torch.float16 else 1e-7 if dtype == torch.float32 else 1e-12
        assert torch.allclose(actual, expected, atol=tolerance, rtol=tolerance)


def test_batched_risk_preserves_ties_underflow_and_zero_mass() -> None:
    rung = Rung(None)
    decision = ((1,), (2,))
    logits = torch.tensor([[0.0, -1000.0, -1001.0], [0.0, 0.0, -math.inf]], dtype=torch.float64)
    reading = torch.tensor([[1.0, 0.0, 0.0], [0.0, 1.0, 0.0]], dtype=torch.float64)
    actual = asked(rung.risk_batch, logits, decision, reading=reading)
    assert actual.tolist() == pytest.approx([1 / (1 + math.e), 0.0])
    tails = torch.tensor([[0.0, -1000.0], [0.0, -math.inf]], dtype=torch.float64)
    assert asked(rung.risk_batch, tails).tolist() == [math.nextafter(0.0, 1.0), 0.0]
    assert asked(rung.risk_batch, torch.empty((0, 2), dtype=torch.float64)).shape == (0,)


def test_batched_risk_uses_reading_ties_with_restricted_temperature(
        ) -> None:
    logits = torch.tensor([[100.0, 0.0, 1.0], [100.0, 1.0, 0.0]], dtype=torch.float64)
    decision = ((1,), (2,))
    rung = Rung(None)
    rung.temperatures[None] = 0.01
    rung.temperatures[decision] = 10.0
    actual = asked(rung.risk_batch, logits, decision)
    expected = torch.tensor([rung.risk(row, decision) for row in logits], dtype=torch.float64)
    assert torch.allclose(actual, expected, atol=1e-12, rtol=1e-12)
    assert actual[0] > 0.5 and actual[1] < 0.5


@pytest.mark.parametrize("dtype,large", [(torch.int64, 2**60), (torch.uint64, 2**63)])
def test_batched_integer_readings_preserve_selection_before_conversion(
        dtype: Any, large: Any) -> None:
    logits = torch.zeros((2, 2, 3), dtype=torch.float64)
    reading = torch.tensor([[[large, large + 1, large // 2], [large + 1, large, large // 2]],
                            [[large, large, large // 2], [0, 0, 0]]], dtype=dtype)
    rung = Rung(None)
    for decision in (((0, 2), (1,)), ((1,), (0, 2)), None):
        actual = asked(rung.risk_batch, logits, decision, reading=reading)
        expected = torch.tensor([[rung.risk(row, decision, reading=weights)
                                  for row, weights in zip(batch, weights_batch)]
                                 for batch, weights_batch in zip(logits, reading)], dtype=torch.float64)
        assert torch.allclose(actual, expected, atol=1e-14, rtol=0)
    assert asked(rung.risk_batch, logits[:0], reading=reading[:0]).shape == (0, 2)


def test_batched_integer_reading_checks_only_selected_values() -> None:
    logits = torch.zeros((2, 3), dtype=torch.float64)
    reading = torch.tensor([[1, 0, -1], [0, 1, -1]], dtype=torch.int64)
    rung_risks = asked(Rung(None).risk_batch, logits, ((0,), (1,)), reading=reading)
    assert rung_risks.tolist() == pytest.approx([0.5, 0.5])
    with pytest.raises(ValueError, match="finite.*nonnegative"):
        asked(Rung(None).risk_batch, logits, reading=reading)


@pytest.mark.parametrize("dtype", [torch.bool, torch.uint8, torch.uint16, torch.uint32, torch.uint64])
def test_batched_integer_reading_accepts_valid_one_hot_values(dtype: Any) -> None:
    logits = torch.tensor([[0.0, -1000.0], [-1000.0, 0.0]], dtype=torch.float64)
    reading = torch.tensor([[1, 0], [0, 1]], dtype=dtype)
    rung = Rung(None)
    assert asked(rung.reading, logits).tolist() == reading.tolist()
    assert torch.equal(asked(rung.risk_batch, logits, reading=reading), asked(rung.risk_batch, logits))


def test_batched_risk_accepts_original_ordering_weights(
        ) -> None:
    low = 1e-300
    high = math.nextafter(low, math.inf)
    weights = ((1.0, low, high, 1e-301), (1.0, high, low, 1e-301))
    observed = [Rung(constant(f"ranked-batch-{i}", row, 1.0)).observe_ranked(None)
                for i, row in enumerate(weights)]
    logits = tensor([row.logits for row in observed])
    ordering = torch.tensor(weights, dtype=torch.float64)
    decision = ((1, 3), (2,))
    rung = Rung(None)
    expected = torch.tensor([rung.risk(row, decision) for row in observed], dtype=torch.float64)
    actual = asked(rung.risk_batch, logits, decision, ordering=ordering)
    assert torch.allclose(actual, expected, atol=1e-12, rtol=1e-12)
    assert not torch.allclose(asked(rung.risk_batch, logits, decision), expected)
    with pytest.raises(ValueError, match="either"):
        asked(rung.risk_batch, logits, decision, reading=torch.ones_like(logits), ordering=ordering)
    with pytest.raises(ValueError, match="shape"):
        asked(rung.risk_batch, logits, decision, ordering=ordering[0])
    with pytest.raises(ValueError, match="floating-point"):
        asked(rung.risk_batch, logits, decision, ordering=torch.ones_like(logits, dtype=torch.int64))
    invalid = ordering.clone()
    invalid[0, 1] = math.nan
    with pytest.raises(ValueError, match="finite.*nonnegative"):
        asked(rung.risk_batch, logits, decision, ordering=invalid)


def test_batched_risk_rejects_invalid_inputs() -> None:
    rung = Rung(None)
    with pytest.raises(ValueError, match="batch"):
        asked(rung.risk_batch, torch.zeros(2))
    logits = torch.zeros((2, 2), dtype=torch.float64)
    with pytest.raises(ValueError, match="shape"):
        asked(rung.risk_batch, logits, reading=torch.zeros(2))
    for bad in (math.nan, math.inf, -0.1):
        reading = torch.tensor([[0.5, 0.5], [0.5, bad]])
        with pytest.raises(ValueError, match="finite.*nonnegative"):
            asked(rung.risk_batch, logits, reading=reading)
    with pytest.raises(ValueError, match="positive mass"):
        asked(rung.risk_batch, torch.tensor([[0.0, 1.0], [-math.inf, -math.inf]]))


def test_batched_risk_ignores_unselected_reused_reading_values(
        ) -> None:
    logits = torch.tensor([[0.0, 1.0, 0.0], [1.0, 0.0, 0.0]], dtype=torch.float64)
    reading = torch.tensor([[0.5, 0.5, math.nan], [0.5, 0.5, math.inf]], dtype=torch.float64)
    decision = ((0,), (1,))
    rung = Rung(None)
    actual = asked(rung.risk_batch, logits, decision, reading=reading)
    expected = torch.tensor([rung.risk(row, decision, reading=read) for row, read in zip(logits, reading)],
                            dtype=torch.float64)
    assert torch.allclose(actual, expected)


def test_batched_risk_preserves_gradients() -> None:
    logits = torch.tensor([[0.1, -0.2, 0.3], [1.0, -1.0, 0.0]],
                          dtype=torch.float64, requires_grad=True)
    decision = ((0, 2), (1,))
    asked(Rung(None).risk_batch, logits, decision).sum().backward()
    expected = logits.detach().clone().requires_grad_()
    expected.softmax(dim=-1)[:, 1].sum().backward()
    assert logits.grad is not None and expected.grad is not None
    assert torch.allclose(logits.grad, expected.grad)


def test_batched_ranked_risk_preserves_logit_gradients() -> None:
    logits = torch.tensor([[2.0, 0.0, 1.0], [0.0, 1.0, 2.0]],
                          dtype=torch.float64, requires_grad=True)
    ordering = torch.tensor([[0.0, 1.0, 0.0], [1.0, 0.0, 0.0]], dtype=torch.float64)
    asked(Rung(None).risk_batch, logits, ordering=ordering).sum().backward()
    expected = logits.detach().clone().requires_grad_()
    probabilities = expected.softmax(dim=-1)
    ((1 - probabilities[0, 1]) + (1 - probabilities[1, 0])).backward()
    assert logits.grad is not None and expected.grad is not None
    assert torch.allclose(logits.grad, expected.grad)


def test_batched_integer_reading_preserves_logit_gradients() -> None:
    logits = torch.zeros((2, 3), dtype=torch.float64, requires_grad=True)
    large = 2**60
    reading = torch.tensor([[large, large + 1, 0], [large + 1, large, 0]], dtype=torch.int64)
    asked(Rung(None).risk_batch, logits, ((0, 2), (1,)), reading=reading).sum().backward()
    expected = logits.detach().clone().requires_grad_()
    probabilities = expected.softmax(dim=-1)
    (probabilities[0, 0] + probabilities[0, 2] + probabilities[1, 1]).backward()
    assert logits.grad is not None and expected.grad is not None
    assert torch.allclose(logits.grad, expected.grad)


def test_batched_zero_risk_has_finite_gradients() -> None:
    logits = torch.tensor([[0.0, -math.inf], [1.0, -math.inf]], dtype=torch.float64, requires_grad=True)
    risk = asked(Rung(None).risk_batch, logits)
    assert risk.tolist() == [0.0, 0.0]
    risk.sum().backward()
    assert logits.grad is not None
    assert torch.isfinite(logits.grad).all() and torch.count_nonzero(logits.grad) == 0


@pytest.mark.parametrize("device", ["mps", "cuda"])
def test_accelerator_batched_risk_matches_individual_calls(device: str) -> None:
    available = (torch.backends.mps.is_available() if device == "mps" else torch.cuda.is_available())
    if not available:
        pytest.skip(f"{device} is unavailable")
    logits = torch.tensor([[0.1, -0.2, 0.3], [1.0, -1.0, 0.0]], dtype=torch.float32, device=device)
    rung = Rung(None)
    decision = ((0, 2), (1,))
    actual = asked(rung.risk_batch, logits, decision)
    expected = torch.tensor([rung.risk(row, decision) for row in logits], dtype=torch.float64)
    if device == "mps":
        assert actual.device.type == "cpu"
    assert torch.allclose(actual.cpu(), expected, atol=1e-7)


@pytest.mark.parametrize("device", ["mps", "cuda"])
def test_accelerator_batched_risk_preserves_gradients(device: str) -> None:
    available = (torch.backends.mps.is_available() if device == "mps" else torch.cuda.is_available())
    if not available:
        pytest.skip(f"{device} is unavailable")
    logits = torch.tensor([[0.1, -0.2, 0.3], [1.0, -1.0, 0.0]],
                          dtype=torch.float32, device=device, requires_grad=True)
    decision = ((0, 2), (1,))
    asked(Rung(None).risk_batch, logits, decision).sum().backward()
    expected = logits.detach().cpu().double().requires_grad_()
    expected.softmax(dim=-1)[:, 1].sum().backward()
    assert logits.grad is not None and expected.grad is not None
    assert torch.allclose(logits.grad.cpu().double(), expected.grad, atol=1e-7)
    zero = torch.tensor([[0.0, -math.inf], [1.0, -math.inf]], device=device, requires_grad=True)
    asked(Rung(None).risk_batch, zero).sum().backward()
    assert zero.grad is not None and bool(torch.isfinite(zero.grad).all())


def test_mps_batched_risk_accepts_cpu_ordering_weights() -> None:
    if not torch.backends.mps.is_available():
        pytest.skip("mps is unavailable")
    from nca.ladder import RankedObservation

    low = 1e-30
    high = math.nextafter(low, math.inf)
    weights = ((1.0, low, high, 1e-31), (1.0, high, low, 1e-31))
    logits = torch.tensor([[-0.0, -69.1, -69.1, -71.4], [-0.0, -69.1, -69.1, -71.4]],
                          dtype=torch.float32, device="mps")
    ordering = torch.tensor(weights, dtype=torch.float64)
    decision = ((1, 3), (2,))
    rung = Rung(None)
    actual = asked(rung.risk_batch, logits, decision, ordering=ordering)
    expected = torch.tensor([rung.risk(RankedObservation(row, order), decision)
                             for row, order in zip(logits, weights)], dtype=torch.float64)
    assert actual.device.type == "cpu"
    assert torch.allclose(actual, expected, atol=1e-6, rtol=1e-6)


@pytest.mark.parametrize("dtype", [torch.float16, torch.float32, torch.float64, torch.int64, torch.uint64])
def test_batched_grouped_distributions_match_individual_rows(
        dtype: torch.dtype) -> None:
    maximum = torch.iinfo(dtype).max if not dtype.is_floating_point else 10
    logits = torch.tensor([[[maximum, maximum - 1, 0, 1, 2, 3], [0, 1, 2, 3, 4, maximum]],
                           [[1, 0, 4, 3, 2, 5], [3, 4, 5, 0, 1, 2]]], dtype=dtype)
    decision = ((0, 2), (1,), (3, 4))
    rung = Rung(None)
    actual = asked(rung.distribution, logits, decision)
    actual_logs = asked(rung.log_distribution, logits, decision)
    expected = torch.stack([torch.stack([asked(rung.distribution, row, decision) for row in batch])
                            for batch in logits])
    expected_logs = torch.stack([torch.stack([asked(rung.log_distribution, row, decision) for row in batch])
                                 for batch in logits])
    assert actual.shape == (2, 2, 3) and actual.dtype == expected.dtype
    assert actual_logs.shape == (2, 2, 3) and actual_logs.dtype == torch.float64
    tolerance = 1e-3 if dtype == torch.float16 else 1e-7
    assert torch.allclose(actual, expected, atol=tolerance, rtol=tolerance)
    assert torch.allclose(actual_logs, expected_logs, atol=1e-12, rtol=1e-12)


def test_batched_grouped_distributions_preserve_gradients() -> None:
    logits = torch.tensor([[0.1, -0.2, 0.3], [1.0, -1.0, 0.0]],
                          dtype=torch.float64, requires_grad=True)
    decision = ((0, 2), (1,))
    rung = Rung(None)
    result = asked(rung.distribution, logits, decision)[:, 0].sum()
    result.backward()
    expected = logits.detach().clone().requires_grad_()
    (expected.softmax(dim=-1)[:, [0, 2]].sum()).backward()
    assert logits.grad is not None and expected.grad is not None
    assert torch.allclose(logits.grad, expected.grad)
    logits = logits.detach().clone().requires_grad_()
    asked(rung.log_distribution, logits, decision)[:, 0].sum().backward()
    expected = logits.detach().clone().requires_grad_()
    torch.logsumexp(expected.log_softmax(dim=-1)[:, [0, 2]], dim=-1).sum().backward()
    assert logits.grad is not None and expected.grad is not None
    assert torch.allclose(logits.grad, expected.grad)


@pytest.mark.parametrize("logarithmic", [False, True])
@pytest.mark.parametrize("dtype", [torch.float32, torch.float64])
def test_grouped_rows_of_every_number_are_read_alike(dtype: torch.dtype, logarithmic: bool) -> None:
    decision = ((0, 2, 4, 6), (1, 3, 5, 7))
    rung = Rung(None)
    method = rung.log_distribution if logarithmic else rung.distribution
    for rows in (2, 1025, 2049):
        scores = torch.arange(rows * 8, dtype=dtype).reshape(rows, 8)
        expected = scores.double().softmax(dim=1).reshape(rows, 4, 2).sum(dim=1)
        torch.testing.assert_close(asked(method, scores, decision), expected.log() if logarithmic else expected.to(dtype))


def test_probabilities_round_after_repeated_group_runs() -> None:
    # Each tiny contribution is below half an FP32 ulp of the first one.
    logits = np.array([0, -18, 0, -18, -18, -18], dtype=np.float32)
    output = asked(Rung(None).distribution, torch.from_numpy(logits), ((0, 1, 3, 4, 5), (2,)))
    weights = np.exp(logits.astype(np.float64))
    expected = np.bincount([0, 0, 1, 0, 0, 0], weights / weights.sum())
    np.testing.assert_array_equal(output.numpy(), expected.astype(np.float32))


def test_batched_grouped_distributions_reject_invalid_rows() -> None:
    decision = ((0,), (1,))
    rung = Rung(None)
    for bad in (math.nan, math.inf):
        logits = torch.tensor([[0.0, 1.0], [0.0, bad]], dtype=torch.float64)
        for call in (rung.distribution, rung.log_distribution):
            with pytest.raises(ValueError, match="positive mass"):
                call(logits, decision)
    logits = torch.tensor([[0.0, 1.0], [-math.inf, -math.inf]], dtype=torch.float64)
    for call in (rung.distribution, rung.log_distribution):
        with pytest.raises(ValueError, match="positive mass"):
            call(logits, decision)


def test_batched_grouped_distributions_ignore_unselected_logits(
        ) -> None:
    logits = torch.tensor([[0.0, 1.0, math.nan], [1.0, 0.0, math.inf]], dtype=torch.float64)
    expected = torch.softmax(torch.tensor([[0.0, 1.0], [1.0, 0.0]], dtype=torch.float64), dim=-1)
    rung = Rung(None)
    decision = ((0,), (1,))
    assert torch.allclose(asked(rung.distribution, logits, decision), expected)
    assert torch.allclose(asked(rung.log_distribution, logits, decision), expected.log())


def test_batched_grouped_distributions_support_zero_mass_entries_and_empty_batches(
        ) -> None:
    decision = ((0,), (1,), (2,))
    rung = Rung(None)
    logits = torch.tensor([[0.0, -math.inf, -1000.0], [-1.0, -math.inf, 0.0]], dtype=torch.float64)
    result = asked(rung.distribution, logits, decision)
    logs = asked(rung.log_distribution, logits, decision)
    assert result[:, 1].tolist() == [0.0, 0.0]
    assert logs[:, 1].tolist() == [-math.inf, -math.inf]
    assert logs[0, 2].item() == pytest.approx(-1000.0)
    assert asked(rung.distribution, torch.empty((0, 3), dtype=torch.float64), decision).shape == (0, 3)
    assert asked(rung.log_distribution, torch.empty((0, 3), dtype=torch.float64), decision).shape == (0, 3)


def test_batched_grouped_distributions_handle_extreme_temperature(
        ) -> None:
    decision = ((0, 2), (1,))
    rung = Rung(None)
    rung.temperatures[decision] = 1e308
    logits = torch.tensor([[1e308, -1e308, 0.0], [-1e308, 1e308, 0.0]], dtype=torch.float64)
    probabilities = torch.tensor([[1.0, -1.0, 0.0], [-1.0, 1.0, 0.0]], dtype=torch.float64).softmax(dim=-1)
    expected = torch.stack((probabilities[:, [0, 2]].sum(dim=-1), probabilities[:, 1]), dim=-1)
    assert torch.allclose(asked(rung.distribution, logits, decision), expected)
    assert torch.allclose(asked(rung.log_distribution, logits, decision), expected.log())


@pytest.mark.parametrize("device", ["mps", "cuda"])
def test_accelerator_batched_grouped_distributions_and_gradients(device: str) -> None:
    available = (torch.backends.mps.is_available() if device == "mps" else torch.cuda.is_available())
    if not available:
        pytest.skip(f"{device} is unavailable")
    logits = torch.tensor([[0.1, -0.2, 0.3], [1.0, -1.0, 0.0]],
                          dtype=torch.float32, device=device, requires_grad=True)
    decision = ((0, 2), (1,))
    rung = Rung(None)
    actual = asked(rung.distribution, logits, decision)
    logs = asked(rung.log_distribution, logits, decision)
    expected = logits.detach().cpu().double().softmax(dim=-1)
    expected = torch.stack((expected[:, [0, 2]].sum(dim=-1), expected[:, 1]), dim=-1)
    assert torch.allclose(actual.cpu().double(), expected, atol=1e-7)
    assert torch.allclose(logs.cpu(), expected.log(), atol=1e-7)
    logs[:, 0].sum().backward()
    assert logits.grad is not None and bool(torch.isfinite(logits.grad).all())


def test_mps_batched_grouped_unsigned_logits_keep_local_order() -> None:
    if not torch.backends.mps.is_available():
        pytest.skip("mps is unavailable")
    maximum = torch.iinfo(torch.uint64).max
    logits = torch.tensor([[maximum, maximum - 1, 0], [0, maximum - 1, maximum]],
                          dtype=torch.uint64, device="mps").cpu()
    decision = ((1,), (2,))
    scores = torch.tensor([[0.0, -float(maximum - 1)], [-1.0, 0.0]], dtype=torch.float64)
    rung = Rung(None)
    assert torch.allclose(asked(rung.distribution, logits, decision).cpu().double(), scores.softmax(dim=-1), atol=1e-7)
    assert torch.allclose(asked(rung.log_distribution, logits, decision), scores.log_softmax(dim=-1), atol=1e-7)


@pytest.mark.parametrize("device", ["mps", "cuda"])
def test_accelerator_batched_readings_shift_each_row(device: str) -> None:
    available = (torch.backends.mps.is_available() if device == "mps" else torch.cuda.is_available())
    if not available:
        pytest.skip(f"{device} is unavailable")
    maximum = torch.iinfo(torch.int64).max
    logits = torch.tensor([[maximum, maximum - 1], [0, 1]], dtype=torch.int64, device=device)
    expected = torch.tensor([[0.0, -1.0], [0.0, 1.0]], dtype=torch.float64).softmax(dim=-1)
    assert torch.allclose(asked(Rung(None).reading, logits).cpu().double(), expected, atol=1e-7)
    rung = Rung(None)
    rung.temperatures[None] = 1e39
    logits = torch.tensor([[3e38, -3e38], [-3e38, 3e38]], dtype=torch.float32, device=device)
    expected = torch.tensor([[0.3, -0.3], [-0.3, 0.3]], dtype=torch.float64).softmax(dim=-1)
    assert torch.allclose(asked(rung.reading, logits).cpu().double(), expected, atol=1e-7)


@pytest.mark.parametrize("dtype", [torch.uint8, torch.uint16, torch.uint32, torch.uint64,
                                  torch.int8, torch.int16, torch.int32, torch.int64])
def test_integer_logit_calibration_preserves_order_and_group_probabilities(dtype: Any) -> None:
    bounds = torch.iinfo(dtype)
    logits = torch.tensor([bounds.max, bounds.max - 1, bounds.min], dtype=dtype)
    scores = torch.tensor([0.0, -1.0, float(bounds.min - bounds.max)], dtype=torch.float64)
    expected = torch.softmax(scores, dim=0)
    rung = Rung(None)
    decision = ((0,), (1,), (2,))
    assert torch.allclose(asked(rung.reading, logits).double(), expected, atol=1e-7)
    assert torch.allclose(asked(rung.distribution, logits, decision).double(), expected, atol=1e-7)
    assert asked(rung.distribution, logits, decision).is_floating_point()
    assert torch.allclose(asked(rung.log_distribution, logits, decision), scores.log_softmax(dim=0), atol=1e-7)
    assert rung.risk(logits, decision) == pytest.approx(expected[1].item(), abs=1e-7)


@pytest.mark.parametrize("dtype", [torch.uint8, torch.uint64, torch.int8, torch.int64])
def test_integer_logit_restriction_preserves_local_differences(dtype: Any) -> None:
    bounds = torch.iinfo(dtype)
    logits = torch.tensor([bounds.max, bounds.min, bounds.min + 1], dtype=dtype)
    expected = torch.softmax(torch.tensor([-1.0, 0.0], dtype=torch.float64), dim=0)
    rung = Rung(None)
    decision = ((1,), (2,))
    assert torch.allclose(asked(rung.distribution, logits, decision).double(), expected, atol=1e-7)
    assert torch.allclose(asked(rung.log_distribution, logits, decision), expected.log(), atol=1e-7)
    # Beside the largest class binary64 tells the other two apart in eight bits, and not in 64, where the first of the two is taken.
    assert rung.risk(logits, decision) == pytest.approx(expected[0 if bounds.bits == 8 else 1].item(), abs=1e-7)


def test_unsigned_integer_logits_across_signed_boundary() -> None:
    logits = torch.tensor([2**63 - 1, 2**63], dtype=torch.uint64)
    expected = torch.softmax(torch.tensor([-1.0, 0.0], dtype=torch.float64), dim=0)
    rung = Rung(None)
    assert torch.allclose(asked(rung.reading, logits).double(), expected, atol=1e-7)
    assert torch.allclose(asked(rung.distribution, logits, ((0,), (1,))).double(), expected, atol=1e-7)
    assert rung.risk(logits) == pytest.approx(expected[0].item(), abs=1e-7)


@pytest.mark.parametrize("dtype", [torch.int64, torch.uint64])
def test_batched_integer_ordering_chooses_exactly(dtype: torch.dtype) -> None:
    rows = ([[2**63 - 1, 2**63, 2**62], [2**64 - 1, 2**63, 2**62]] if dtype == torch.uint64 else
            [[2**60, 2**60 + 1, 2**59], [2**60 + 1, 2**60, 2**59]])
    logits, decision = torch.zeros((2, 3), dtype=torch.float64), ((0, 2), (1,))
    reading = torch.tensor(rows, dtype=dtype)
    assert asked(Rung(None).risk_batch, logits, decision, reading=reading).tolist() == pytest.approx([2 / 3, 1 / 3])
    with pytest.raises(ValueError, match="finite.*nonnegative"):
        asked(Rung(None).risk_batch, logits, decision, reading=torch.tensor([[-1, 0, 1], [1, 0, 0]]))


@pytest.mark.parametrize("device", ["mps", "cuda"])
def test_accelerator_integer_logit_reading_preserves_adjacent_values(device: str) -> None:
    available = (torch.backends.mps.is_available() if device == "mps" else torch.cuda.is_available())
    if not available:
        pytest.skip(f"{device} is unavailable")
    maximum = torch.iinfo(torch.int64).max
    logits = torch.tensor([maximum, maximum - 1], dtype=torch.int64, device=device)
    expected = torch.softmax(torch.tensor([0.0, -1.0], dtype=torch.float64), dim=0)
    rung = Rung(None)
    assert torch.allclose(asked(rung.reading, logits).cpu().double(), expected, atol=1e-7)
    assert torch.allclose(asked(rung.distribution, logits, ((0,), (1,))).cpu().double(), expected, atol=1e-7)


@pytest.mark.parametrize("dtype", [torch.float16, torch.float32, torch.int64, torch.uint64])
def test_mps_calibration_handles_temperature_below_device_range(dtype: Any) -> None:
    if not torch.backends.mps.is_available():
        pytest.skip("mps is unavailable")
    rung = Rung(None)
    decision = ((0,), (1,))
    rung.temperatures[None] = 1e-100
    rung.temperatures[decision] = 1e-100
    logits = torch.tensor([1, 0], dtype=dtype, device="mps")
    assert asked(rung.reading, logits).cpu().tolist() == [1.0, 0.0]
    assert asked(rung.distribution, logits, decision).cpu().tolist() == [1.0, 0.0]
    assert rung.risk(logits, decision) == math.nextafter(0.0, 1.0)
    actual = asked(rung.log_distribution, logits, decision)
    assert actual.device.type == "cpu" and actual.dtype == torch.float64
    assert actual[0].item() == 0.0
    assert actual[1].item() == pytest.approx(-1e100)


def test_mps_calibration_handles_temperature_above_device_range() -> None:
    if not torch.backends.mps.is_available():
        pytest.skip("mps is unavailable")
    rung = Rung(None)
    rung.temperatures[None] = 1e39
    logits = torch.tensor([3e38, -3e38], dtype=torch.float32, device="mps")
    expected = torch.softmax(logits.cpu().double() / 1e39, dim=0)
    assert torch.allclose(asked(rung.reading, logits).cpu().double(), expected, atol=1e-7)


def test_mps_half_temperature_promotion_preserves_gradients() -> None:
    if not torch.backends.mps.is_available():
        pytest.skip("mps is unavailable")
    rung = Rung(None)
    rung.temperatures[None] = 1e-5
    logits = torch.tensor([1e-5, 0.0], dtype=torch.float16, device="mps", requires_grad=True)
    probability = asked(rung.reading, logits)[0]
    probability.backward()
    expected_probability = torch.softmax(logits.detach().cpu().double() / 1e-5, dim=0)[0].item()
    expected_gradient = expected_probability * (1 - expected_probability) / 1e-5
    assert probability.item() == pytest.approx(expected_probability, abs=5e-4)
    assert logits.grad is not None
    assert logits.grad[0].item() == pytest.approx(expected_gradient, rel=1e-3)
    assert logits.grad[1].item() == pytest.approx(-expected_gradient, rel=1e-3)


def test_mps_log_distribution_preserves_gradients_across_cpu_copy() -> None:
    if not torch.backends.mps.is_available():
        pytest.skip("mps is unavailable")
    logits = torch.tensor([1.0, 0.0], dtype=torch.float32, device="mps", requires_grad=True)
    actual = asked(Rung(None).log_distribution, logits, ((0,), (1,)))
    assert actual.device.type == "cpu" and actual.dtype == torch.float64
    actual[0].backward()
    expected = torch.tensor([1.0, 0.0], dtype=torch.float64, requires_grad=True)
    expected.log_softmax(dim=0)[0].backward()
    assert logits.grad is not None and expected.grad is not None
    assert torch.allclose(logits.grad.cpu().double(), expected.grad, atol=1e-7)


@pytest.mark.parametrize("dtype", [torch.int64, torch.uint64])
def test_mps_restricted_log_distribution_preserves_large_integer_differences(dtype: Any) -> None:
    if not torch.backends.mps.is_available():
        pytest.skip("mps is unavailable")
    maximum = torch.iinfo(dtype).max
    logits = torch.tensor([0, maximum - 1, maximum], dtype=dtype, device="mps").cpu()
    actual = asked(Rung(None).log_distribution, logits, ((1,), (2,)))
    expected = torch.tensor([-1.0, 0.0], dtype=torch.float64).log_softmax(dim=0)
    assert actual.device.type == "cpu" and torch.allclose(actual, expected)


def test_mps_wide_sparse_log_distribution() -> None:
    if not torch.backends.mps.is_available():
        pytest.skip("mps is unavailable")
    logits = torch.zeros(4_000_001, dtype=torch.float32, device="mps")
    logits[-1] = 1.0
    actual = asked(Rung(None).log_distribution, logits, ((0,), (4_000_000,)))
    expected = torch.tensor([0.0, 1.0], dtype=torch.float64).log_softmax(dim=0)
    assert actual.device.type == "cpu" and torch.allclose(actual, expected)


@pytest.mark.parametrize("dtype", [torch.uint8, torch.uint16, torch.uint32, torch.uint64])
def test_calibration_accepts_unsigned_integer_labels(dtype: Any) -> None:
    rung = Rung(constant("unsigned-labels", (0.4, 0.6), 1.0))
    rung.calibrate([0, 1, 2, 3], torch.tensor([0, 1, 0, 1], dtype=dtype))
    assert rung.held_out is not None
    assert rung.held_out[1].format == "q"
    assert rung.held_out[1].tolist() == [0, 1, 0, 1]


def test_calibration_rejects_unsigned_labels_outside_signed_range_atomically() -> None:
    rung = Rung(constant("large-unsigned-label", (0.4, 0.6), 1.0))
    rung.calibrate([0], torch.tensor([1], dtype=torch.uint64))
    before = held(rung)
    with pytest.raises(ValueError, match="valid class indices"):
        rung.calibrate([0], torch.tensor([2**64 - 1], dtype=torch.uint64))
    assert held(rung) == before


def test_calibration_fits_the_entries_of_a_decision_as_the_reference_does() -> None:
    rng = np.random.default_rng(638)
    tied = np.array([[2, 2, 2, -1, 0, -1, 2, 0], [3, -1, 3, 3, 0, -1, 3, 3], [-1, -1, 2, 2, 2, -1, -1, 2]])
    cases = [(rng.normal(size=(100, 8)), rng.integers(0, 8, size=100)),
             (np.tile(tied, (4, 1)), np.arange(12) % 8), (rng.uniform(-1, 1, size=(9, 8)) * 1e308, np.arange(9) % 8),
             (rng.uniform(-744, 709, size=(12, 8)), rng.integers(0, 8, size=12))]
    decisions = (None, ((7, 0, 4), (2, 3)), (5, (1, 2)), ((0, 1, 2, 3), 4, 5, 6, 7), (7, 6, 5, 4, 3, 2, 1, 0), (3,))
    for logits, labels in cases:
        for decision in decisions:
            kept = torch.tensor(logits, dtype=torch.float64), torch.tensor(labels, dtype=torch.int64)
            found, sought = Rung(None, held_out=kept), ladder_reference.Rung(None, held_out=kept)
            sought.temperatures[None] = 1.0
            found.temperatures[None] = 1.0
            assert found.temperature(decision) == sought.temperature(decision)


def test_restricted_calibration_refuses_classes_that_were_not_observed() -> None:
    rung = Rung(None, held_out=(torch.zeros((2, 3), dtype=torch.float64), torch.tensor([0, 1])))
    with pytest.raises(IndexError):
        rung.temperature(((0,), (7,)))


def test_missing_restricted_calibration_goes_away_with_new_observations() -> None:
    from nca.ladder import MissingCalibrationError

    rung = Rung(constant("missing-cache", (0.5, 0.3, 0.2), 1.0))
    rung.calibrate([0, 0], torch.tensor([0, 0]))
    decision = ((1,), (2,))
    for _ in range(3):
        with pytest.raises(MissingCalibrationError):
            rung.temperature(decision)
    with pytest.raises(ValueError):
        rung.calibrate([0], torch.tensor([3]))
    with pytest.raises(MissingCalibrationError):
        rung.temperature(decision)
    rung.calibrate([0, 0], torch.tensor([1, 2]))
    assert rung.temperature(decision) > 0
    rung.held_out = (torch.zeros((1, 3), dtype=torch.float64), torch.tensor([0]))
    rung.temperatures = {None: 1.0}
    with pytest.raises(MissingCalibrationError):
        rung.temperature(decision)


def test_single_entry_takes_the_plain_temperature_until_a_label_names_it() -> None:
    rung = Rung(constant("single-default-cache", (0.5, 0.5), 1.0))
    decision = ((1,),)
    rung.calibrate([0, 0], torch.tensor([0, 0]))
    assert rung.temperature(decision) == 1.0
    assert decision not in rung.temperatures
    rung.held_out = (torch.zeros((1, 2), dtype=torch.float64), torch.tensor([1]))
    assert rung.temperature(decision) == pytest.approx(0.1)
    rung.calibrate([0, 0], torch.tensor([1, 1]))
    assert rung.temperature(decision) == pytest.approx(0.1)


def test_missing_calibration_does_not_break_serialization() -> None:
    import pickle
    from nca.ladder import MissingCalibrationError

    rung = Rung(None)
    rung.held_out = (torch.zeros((1, 3), dtype=torch.float64), torch.tensor([0]))
    with pytest.raises(MissingCalibrationError):
        rung.temperature(((1,), (2,)))
    restored = pickle.loads(pickle.dumps(rung))
    assert held(restored) == held(rung)
    with pytest.raises(MissingCalibrationError):
        restored.temperature(((1,), (2,)))


def test_claims_are_read_in_the_order_in_which_earlier_versions_wrote_them() -> None:
    from nca.ladder import CALIBRATION, attested, calibration
    from nca.objects import Attestation

    earlier = {"temperatures": [
        [[0, 1, 2], 2.0], [[0, [1, 2]], 7e-05], [[10, 2], 3.0], [[2, 10], 0.1], [[[0, 1], 2], 1e+22], [[[3, 4]], 5e-324],
        [None, 1]]}
    expert = Constant(Manifest("constant", "1", Contract(("x",), "dist")), (1.0,))
    rung = attested(expert, Attestation("expert", CALIBRATION, earlier))
    assert dict(rung.temperatures) == {None: 1.0, (0, 1, 2): 2.0, (0, (1, 2)): 7e-05, ((0, 1), 2): 1e+22, (2, 10): 0.1,
                                       ((3, 4),): 5e-324, (10, 2): 3.0}
    assert calibration(rung, "expert").claim == {"temperatures": [
        [None, 1.0], [[0, 1, 2], 2.0], [[0, [1, 2]], 7e-05], [[[0, 1], 2], 1e+22], [[2, 10], 0.1], [[[3, 4]], 5e-324],
        [[10, 2], 3.0]]}


@pytest.mark.parametrize("pairs", [
    3, [[None]], [[None, 0.0]], [[None, "1"]], [[[], 1.0]], [[[[]], 1.0]], [[[0, 0], 1.0]], [[[-1], 1.0]], [[[0.5], 1.0]]])
def test_a_claim_must_state_a_temperature_for_each_decision(pairs: Any) -> None:
    from nca.ladder import CALIBRATION, attested
    from nca.objects import Attestation

    expert = Constant(Manifest("constant", "1", Contract(("x",), "dist")), (1.0,))
    with pytest.raises(ValueError):
        attested(expert, Attestation("expert", CALIBRATION, {"temperatures": pairs}))


def test_older_serialized_rung_state_restores_missing_calibration() -> None:
    from nca.ladder import MissingCalibrationError

    restored = Rung.__new__(Rung)
    restored.__setstate__({
        "module": None,
        "temperatures": {},
        "held_out": (torch.zeros((1, 3), dtype=torch.float64), torch.tensor([0])),
    })
    for _ in range(2):
        with pytest.raises(MissingCalibrationError):
            restored.temperature(((1,), (2,)))


def test_restricted_calibration_reads_only_requested_columns() -> None:
    width = 100_000
    logits = torch.arange(4 * width, dtype=torch.float64).reshape(4, width)
    labels = torch.tensor([width - 1, 7, 2, 17], dtype=torch.int64)
    rung = Rung(None, held_out=(logits, labels))
    kept = logits[[0, 2, 3]][:, [2, 17, width - 1]]
    assert rung.temperature(((2, 17), (width - 1,))) == ladder_reference.Rung._fit(
        kept, torch.tensor([1, 0, 0]), ((0, 1), (2,)))


@pytest.mark.parametrize("grouped", [False, True])
def test_temperature_fit_matches_the_reference(grouped: bool) -> None:
    rng = np.random.default_rng(522)
    entries = ((0, 2), (1, 3, 4), (5, 6, 7)) if grouped else None
    cases = []
    for _ in range(8):
        logits = torch.tensor(rng.normal(0, 3, size=(37, 8)), dtype=torch.float64)
        labels = torch.tensor(rng.integers(0, 3 if grouped else 8, size=37), dtype=torch.int64)
        cases.append((logits, labels))
    for temperature in (0.4, 1.0, 2.5):
        raw = rng.normal(0, 2, size=(200, 8))
        scaled = raw / temperature
        probabilities = np.exp(scaled - scaled.max(axis=1, keepdims=True))
        probabilities /= probabilities.sum(axis=1, keepdims=True)
        if grouped:
            probabilities = np.stack([probabilities[:, list(entry)].sum(axis=1)
                                      for entry in entries], axis=1)
        draws = rng.random((200, 1))
        targets = (draws > probabilities.cumsum(axis=1)).sum(axis=1)
        cases.append((torch.tensor(raw, dtype=torch.float64),
                      torch.tensor(targets, dtype=torch.int64)))
    for logits, labels in cases:
        assert fitted(logits, labels, entries) == ladder_reference.Rung._fit(logits, labels, entries)


def test_temperature_fit_respects_permuted_singleton_entries() -> None:
    logits = asked(Rung(constant("singleton-order", (0.99, 0.01), 1.0)).observe, None).unsqueeze(0)
    labels = torch.tensor([0], dtype=torch.int64)
    assert fitted(logits, labels) == 0.1
    assert fitted(logits, labels, ((1,), (0,))) == 8.0
    assert fitted(logits, labels, ((1,), (0,))) == fitted(logits[:, [1, 0]], labels)
    assert fitted(logits, labels, ((1,),)) == 0.1


@pytest.mark.parametrize("grouped", [False, True])
@pytest.mark.parametrize("rows", [1, 8, 100])
@pytest.mark.parametrize("dtype,high,low", [
    (torch.float64, 1e308, -1e308),
    (torch.float32, 3e38, 2e38),
])
def test_temperature_fit_stabilizes_large_finite_logits(grouped: bool, rows: int, dtype: Any, high: float, low: Any) -> None:
    logits = torch.tensor([[high, low, low]] * rows, dtype=dtype)
    labels = torch.ones(rows, dtype=torch.int64)
    entries = ((0, 2), (1,)) if grouped else None
    assert fitted(logits, labels, entries) == 8.0
    if grouped:
        rung = Rung(None)
        rung.held_out = (logits, labels)
        assert rung.temperature(((0, 2), (1,))) == 8.0


def test_held_out_log_weights_must_be_finite() -> None:
    for bad in (-math.inf, math.inf, math.nan):
        with pytest.raises(ValueError, match="finite log weights"):
            Rung(None, held_out=(torch.tensor([[1.0, bad]], dtype=torch.float64), torch.tensor([0])))


@pytest.mark.parametrize("bad", [-100, -1, 3])
def test_held_out_labels_must_be_classes(bad: Any) -> None:
    logits = torch.tensor([[1e308, -1e308, -1e308]] * 2, dtype=torch.float64)
    with pytest.raises(ValueError, match="valid class indices"):
        Rung(None, held_out=(logits, torch.tensor([bad, 1])))


@pytest.mark.parametrize("grouped", [False, True])
def test_temperature_fits_match_the_reference_at_every_size(grouped: bool) -> None:
    rng = np.random.default_rng(86)
    entries = ((5, 1), (2, 3, 4, 0, 6, 7)) if grouped else None
    batches = [(torch.tensor(rng.normal(0, 3, size=(rows, 8)), dtype=torch.float64),
                torch.tensor(rng.integers(0, 2 if grouped else 8, size=rows), dtype=torch.int64))
               for rows in (1, 7, 100, 300, 2100)]
    # Labels the observations favour, so that the fit lies inside the grid.
    batches += [(log, log[:, [5, 2]].argmax(dim=1) if grouped else log.argmax(dim=1)) for log, _ in batches]
    for log, labels in batches:
        assert fitted(log, labels, entries) == ladder_reference.Rung._fit(log, labels, entries)


def test_observation_preserves_small_positive_probabilities() -> None:
    for probability in (1e-18, 1e-100, 1e-300):
        rung = Rung(constant("small", (1.0, probability), 1.0))
        observed = asked(rung.observe, None)
        assert observed.dtype == torch.float64
        assert rung.risk(observed) == pytest.approx(probability, rel=1e-12, abs=0)
    zero = Rung(constant("zero", (1.0, 0.0), 1.0))
    assert zero.risk(asked(zero.observe, None)) == math.nextafter(0.0, 1.0)


def test_ranked_observation_retains_original_restricted_order() -> None:
    class Expert:
        manifest = Manifest("ranked", "1", Contract(("x",), "dist"))
        calls = 0
        def invoke(self, value: Any) -> Any:
            self.calls += 1
            return (1.0, 1e-300, math.nextafter(1e-300, math.inf))

    expert = Expert()
    observed = Rung(expert).observe_ranked(None)
    assert expert.calls == 1
    assert observed.top() == 0
    assert observed.top([1, 2]) == 2
    assert observed.top([2, 1]) == 2
    assert observed.weights[1] < observed.weights[2]
    forced_tie = ladder_module.RankedObservation(torch.tensor([0.0, -1.0, -1.0]), observed.weights)
    assert forced_tie.top([1, 2]) == 2
    equal = ladder_module.RankedObservation(torch.tensor([0.0, 0.0]), (0.5, 0.5))
    assert equal.top([1, 0]) == 1
    values = [0.2, 0.8]
    snapshot = Rung(constant("mutable-output", values, 1.0)).observe_ranked(None)
    values[0] = 1.0
    assert snapshot.top() == 1
    for invalid in ([], [-1], [3], [True]):
        with pytest.raises(ValueError, match="class indices"):
            observed.top(invalid)


@pytest.mark.parametrize("bad", [math.nan, math.inf, -math.inf, -0.1])
def test_ranked_selection_rejects_invalid_weights(bad: Any) -> None:
    logits = torch.tensor([0.0, 0.0, 0.0], dtype=torch.float64)
    observation = ladder_module.RankedObservation(logits, (0.5, bad, 0.0))
    reading = ladder_module.RankedReading((0.5, 0.3, 0.2), observation.weights)
    for ranked in (observation, reading):
        with pytest.raises(ValueError, match="finite and nonnegative"):
            ranked.top()
        assert ranked.top([2, 0]) == 0
    with pytest.raises(ValueError, match="finite.*nonnegative"):
        Rung(None).risk(observation)


def test_ranked_selection_preserves_zero_weight_ties() -> None:
    observation = ladder_module.RankedObservation(torch.zeros(3), (1.0, 0.0, 0.0))
    assert observation.top([2, 1]) == 2
    assert Rung(None).risk(observation, ((2,), (1,))) == pytest.approx(0.5)


def test_large_restricted_ranked_selection_preserves_contract() -> None:
    weights = [0.1] * 32
    weights[4] = weights[19] = 0.8
    observation = ladder_module.RankedObservation(torch.zeros(32), tuple(weights))
    indices = tuple(reversed(range(32)))
    assert observation.top(indices) == 19
    assert observation.top(indices + (19,)) == 19
    for bad in (-1, 32, True, 1.5, 2**100):
        with pytest.raises(ValueError, match="class indices"):
            observation.top(indices[:-1] + (bad,))
    weights[7] = math.nan
    invalid = ladder_module.RankedObservation(torch.zeros(32), tuple(weights))
    with pytest.raises(ValueError, match="finite and nonnegative"):
        invalid.top(indices)
    assert invalid.top(tuple(i for i in indices if i != 7)) == 19


def test_restricted_ranked_selection_matches_the_reference() -> None:
    rng = np.random.default_rng(197)
    for _ in range(50):
        weights = tuple(float(x) for x in rng.integers(0, 8, size=64))
        indices = tuple(int(i) for i in rng.integers(0, 64, size=40))
        assert ladder_module._ranked_top(weights, indices) == ladder_reference._ranked_top(weights, indices)


@pytest.mark.parametrize("outside", [10**400, "not-a-weight"])
def test_restricted_ranked_selection_ignores_unconvertible_outside_weights(outside: Any) -> None:
    weights = tuple([0.5] * 31 + [outside])
    observation = ladder_module.RankedObservation(torch.zeros(32), weights)
    assert observation.top(tuple(range(16))) == 0


def test_ranked_indices_follow_identity_and_mutable_lists() -> None:
    weights = tuple(float(i) for i in range(32))
    observation = ladder_module.RankedObservation(torch.zeros(32), weights)
    indices = tuple(range(32))
    assert observation.top(indices) == 31
    bool_indices = (False, True) + indices[2:]
    assert bool_indices == indices
    with pytest.raises(ValueError, match="class indices"):
        observation.top(bool_indices)
    with pytest.raises(ValueError, match="finite and nonnegative"):
        ladder_module.RankedObservation(torch.zeros(2), (0.5, math.nan)).top()
    mutable = list(indices)
    assert observation.top(mutable) == 31
    mutable[-1] = 0
    assert observation.top(mutable) == 30


def test_ranked_risk_uses_original_winner_group() -> None:
    low = 1e-300
    high = math.nextafter(low, math.inf)
    rung = Rung(constant("ranked-risk", (1.0, low, high, 1e-301), 1.0))
    observed = rung.observe_ranked(None)
    groups = ((1, 3), (2,))
    assert observed.top([1, 3, 2]) == 2
    assert rung.risk(observed, groups) == pytest.approx(11 / 21, abs=1e-14)
    assert rung.risk(observed.logits, groups) == pytest.approx(10 / 21, abs=1e-14)
    assert torch.equal(asked(rung.reading, observed), asked(rung.reading, observed.logits))
    assert torch.equal(asked(rung.distribution, observed, groups),
                       asked(rung.distribution, observed.logits, groups))
    # Consumers can select with the same retained ordering.
    assert observed.top([1, 2]) == 2
    arbitrary = ladder_module.RankedObservation(torch.tensor([1000.0, -1000.0]), (0.1, 0.9))
    assert rung.risk(arbitrary, ((0,), (1,))) == 1.0
    for temperature in (0.0, -1.0, math.inf, math.nan):
        rung.temperatures[None] = temperature
        with pytest.raises(ValueError, match="positive finite temperature"):
            rung.risk(observed)
    rng = np.random.default_rng(416)
    for values in rng.dirichlet(np.ones(4), size=12):
        ordinary = Rung(constant("unambiguous", tuple(values), 1.0))
        ranked = ordinary.observe_ranked(None)
        for decision in (None, ((0, 2), (1, 3)), ((0,), (1,), (2, 3))):
            assert ordinary.risk(ranked, decision) == pytest.approx(
                ordinary.risk(ranked.logits, decision), abs=1e-14)


@pytest.mark.parametrize("weights", [(), (0.0, 0.0), (-0.1, 1.0),
                                      (float("nan"), 1.0), (float("inf"), 1.0),
                                      (float("-inf"), 1.0), ((0.1, 0.9),), 1.0])
def test_observation_rejects_invalid_weights(weights: Any) -> None:
    with pytest.raises(ValueError, match="expert output"):
        asked(Rung(constant("invalid", weights, 1.0)).observe, None)


def test_observation_accepts_unnormalized_positive_weights() -> None:
    rung = Rung(constant("weights", (2.0, 1.0), 1.0))
    assert asked(rung.reading, asked(rung.observe, None)).tolist() == pytest.approx([2 / 3, 1 / 3])
    large = Rung(constant("large-weights", (1e308, 1e308), 1.0))
    assert asked(large.reading, asked(large.observe, None)).tolist() == pytest.approx([0.5, 0.5])


def test_observation_logs_match_the_reference() -> None:
    rng = np.random.default_rng(413)
    values = np.concatenate(([0.0, np.nextafter(0.0, 1.0), np.nextafter(1.0, 0.0), 1.0],
                             rng.random(1000), np.exp(rng.uniform(-740, 709, 1000))))
    assert not values[::2].flags.c_contiguous
    for weights in (tuple(values), values[::2], (1.0, 0.0, 1e-300)):
        found = asked(Rung(constant("weights", weights, 1.0)).observe, None).numpy()
        sought = asked(ladder_reference.Rung(constant("weights", weights, 1.0)).observe, None).numpy()
        np.testing.assert_array_equal(found, sought)


def test_observation_keeps_adjacent_weights_in_order() -> None:
    observed = Rung(constant("adjacent", (0.30888158696060686, 0.3088815869606069), 1.0)).observe_ranked(None)
    assert observed.top() == 1


def test_observation_accepts_tensor_containing_sequence() -> None:
    import warnings
    values = (torch.tensor(0.4, requires_grad=True), torch.tensor(0.6))
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        rung = Rung(constant("tensor-values", values, 1.0))
        reading = asked(rung.reading, asked(rung.observe, None))
    assert reading.tolist() == pytest.approx([0.4, 0.6])


@dataclass
class Splitter:
    """Splits a string into characters; alternatives drop the last character."""

    manifest: Manifest = Manifest("split", "1.0.0", Contract(("text",), "seq[ch]"))

    def invoke(self, text: str) -> list[str]:
        return list(text)

    def alternatives(self, text: str) -> Iterator[list[str]]:
        yield list(text)
        yield list(text[:-1])


@dataclass
class Joiner:
    """Reads elements at even positions of odd-length sequences only."""

    manifest: Manifest = Manifest("join", "1.0.0", Contract(("seq[read]",), "out"))

    def demand(self, index: int, demand: Demand) -> Demand:
        def element(i: int, n: int) -> Demand:
            return None if n % 2 and i % 2 == 0 else NOTHING
        return SequenceDemand(element)

    def invoke(self, readings: list[int | None]) -> tuple[int | None, ...]:
        return tuple(readings)


@dataclass
class Argmax:
    manifest: Manifest = Manifest("argmax", "1.0.0", Contract(("dist",), "read"))

    def invoke(self, dist: tuple[float, ...] | None) -> int | None:
        return None if dist is None else int(np.argmax(dist))


def test_solve_reads_only_demanded_elements_of_an_accepted_alternative() -> None:
    reader = constant("reader", (0.001, 0.999), 5.0, Contract(("ch",), "dist"))
    modules = [Splitter(), Joiner(), Argmax(), reader]
    route = plan_stable(modules, ("text",), "out")
    assert route is not None
    ladders = build_ladders(modules, route, {"dist": ([0, 0], torch.tensor([1, 1]))})
    answer = solve(route, ladders, "abcd", delta=1.0)
    # "abcd" has even length, so the consumer reads nothing; "abc" is accepted
    # and only its two even positions are read.
    assert answer.value == (1, None, 1)
    assert answer.cost == pytest.approx(2 * 5.0)
    assert not answer.abstained


def test_solve_session_is_shared_by_generic_consumer_hooks() -> None:
    from nca.selective import solve_many

    events = []
    class Consumer:
        manifest = Manifest("session-consumer", "1.0.0", Contract(("seq[dist]",), "out"))
        def solve_session(self) -> Any:
            token = sum(event[0] == "session" for event in events) + 1
            events.append(("session", token))
            class Session:
                def demand(self, index: int, demand: Demand) -> Demand:
                    events.append(("demand", token))
                    return None
                def certificate(self, readings: Any, risk: Any, distribution: Any) -> dict[int, float]:
                    events.append(("certificate", token))
                    return {i: 0.2 for i in range(len(readings))}
                def floor(self, readings: Any, risk: Any, fixed: Any) -> float:
                    events.append(("floor", token))
                    return 0.0
                def invoke(self, readings: Any) -> int:
                    events.append(("invoke", token))
                    return token
            return Session()

    reader = constant("session-reader", (0.1, 0.9), 1.0, Contract(("ch",), "dist"))
    route = plan_stable([Splitter(), reader, Consumer()], ("text",), "out")
    assert route is not None
    ladders = {"dist": [Rung(reader)]}
    assert solve(route, ladders, "a", 0.1, floors=True).value == 1
    assert {name for name, token in events if token == 1} == {
        "session", "demand", "certificate", "floor", "invoke"}
    answers = solve_many(route, ladders, "a", [0.1, 1.0])
    assert [answer.value for answer in answers] == [2, 2]
    assert len([event for event in events if event[0] == "session"]) == 2


def test_missing_certificate_cannot_meet_infinite_target() -> None:
    from nca.selective import solve_many

    low = Rung(constant("uncertain", (0.4, 0.6), 1.0))
    high = Rung(constant("certain", (0.01, 0.99), 2.0))
    seen = []
    def certificate(readings: Any, risk: Any, distribution: Any) -> dict[int, float] | None:
        return {0: 0.01} if readings[0][1] > 0.9 else None
    result = refine([0], [[low, high]], float("inf"), certificate=certificate,
                    observe=seen.append)
    assert [state.available for state in seen] == [False, True]
    assert seen[0].abstained and not result.abstained and result.cost == 3.0
    missing = refine([0], [[low]], float("inf"), certificate=lambda *_: None)
    assert missing.abstained and not missing.available

    class Consumer:
        manifest = Manifest("no-certificate", "1.0.0", Contract(("seq[dist]",), "out"))
        def certificate(self, readings: Any, risk: Any, distribution: Any) -> None:
            return None
        def invoke(self, readings: Any) -> str:
            return "unverified"
    reader = constant("reader-no-certificate", (0.1, 0.9), 1.0, Contract(("ch",), "dist"))
    route = plan_stable([Splitter(), reader, Consumer()], ("text",), "out")
    assert route is not None
    ladders = {"dist": [Rung(reader)]}
    assert solve(route, ladders, "a", float("inf")).abstained
    assert all(answer.abstained for answer in solve_many(route, ladders, "a", [1.0, float("inf")]))


@pytest.mark.parametrize("account", [
    {0: float("nan")}, {0: float("inf")}, {0: -0.1}, {-1: 0.1},
    {2: 0.1}, {True: 0.1}, {0: 1e308, 1: 1e308},
])
def test_refinement_rejects_invalid_certificate_charges(account: dict[int, float]) -> None:
    rung = Rung(constant("invalid-account-reader", (0.1, 0.9), 1.0))
    with pytest.raises(ValueError, match="certificate charges"):
        refine([0, 0], [[rung], [rung]], 1.0, certificate=lambda *_: account)


def test_refinement_accepts_non_builtin_integral_indices() -> None:
    rung = Rung(constant("numpy-index-reader", (0.1, 0.9), 1.0))
    result = refine([0], [[rung]], 0.5, certificate=lambda *_: {np.int64(0): 0.1})
    assert not result.abstained and result.bound == 0.1


def test_refinement_preserves_small_charges_in_total() -> None:
    rung = Rung(constant("small-charges-reader", (0.1, 0.9), 1.0))
    charges = {0: 1.1186891848835543e-179, 1: 0.15944700478182372,
               2: 0.4537584643973063}
    target = math.nextafter(math.fsum(charges.values()), -math.inf)
    result = refine([0] * 3, [[rung]] * 3, target, certificate=lambda *_: charges)
    assert result.bound >= math.fsum(charges.values())
    assert result.bound > target and result.abstained


@pytest.mark.parametrize("charge, exact", [
    (Fraction(1, 3), Fraction(1, 3)),
    (Decimal("1e-400"), Fraction(1, 10 ** 400)),
    (2 ** 53 + 1, Fraction(2 ** 53 + 1)),
])
def test_refinement_rounds_non_binary64_charge_up(charge: Any, exact: Fraction) -> None:
    rung = Rung(constant("precise-charge-reader", (0.1, 0.9), 1.0))
    result = refine([0], [[rung]], float("inf"), certificate=lambda *_: {0: charge})
    assert Fraction.from_float(result.bound) >= exact


@pytest.mark.parametrize("package", [ladder_reference, ladder_module])
@pytest.mark.parametrize("direction", ["upper", "lower"])
def test_directed_sum_bounds_exact_binary64_sum(package: Any, direction: str) -> None:
    rng = random.Random(321)
    samples = [[0.0, 0.0], [1.0, 1e-300], [float.fromhex("0x0.0000000000001p-1022")]]
    samples.extend([[math.ldexp(rng.random(), rng.randint(-1070, 200))
                     for _ in range(rng.randrange(30))] for _ in range(300)])
    for values in samples:
        actual = getattr(package, f"_{direction}_sum")(values)
        exact = sum(map(Fraction.from_float, values), Fraction())
        assert math.isfinite(actual)
        assert (Fraction.from_float(actual) >= exact if direction == "upper"
                else Fraction.from_float(actual) <= exact)


def test_lower_sum_handles_overflow_conservatively() -> None:
    largest = float.fromhex("0x1.fffffffffffffp+1023")
    assert ladder_module._lower_sum([largest, largest]) == largest


@pytest.mark.parametrize("target", [float("nan"), -1.0])
def test_refinement_and_single_solve_reject_invalid_targets(target: float) -> None:
    rung = Rung(constant("invalid-target-reader", (0.1, 0.9), 1.0))
    with pytest.raises(ValueError, match="target"):
        refine([0], [[rung]], target)
    reader = constant("invalid-target-route", (0.1, 0.9), 1.0, Contract(("ch",), "dist"))
    route = plan_stable([Splitter(), reader, Argmax(), Joiner()], ("text",), "out")
    assert route is not None
    with pytest.raises(ValueError, match="target"):
        solve(route, {"dist": [Rung(reader)]}, "a", target)


def test_risk_is_measured_against_the_decision() -> None:
    from nca.ladder import risk

    reading = torch.tensor([0.27, 0.02, 0.01, 0.70])  # three operators and "none"
    assert risk(reading) == pytest.approx(0.30)
    assert risk(reading, range(3)) == pytest.approx(0.10)


@pytest.mark.parametrize("package", [ladder_reference, ladder_module])
def test_risk_preserves_tiny_alternative_mass(package: Any) -> None:
    probabilities = torch.tensor([1.0, 1e-18, 2e-18], dtype=torch.float64)
    rung = package.Rung(constant("tiny-risk", (1.0, 1e-18, 2e-18), 1.0))
    logits = probabilities.log()
    for classes, expected in ((None, 3e-18), (((0,), (1, 2)), 3e-18),
                              (((0, 1), (2,)), 2e-18)):
        assert package.risk(probabilities, classes) == pytest.approx(expected, rel=1e-14, abs=0)
        assert rung.risk(logits, classes) == pytest.approx(expected, rel=1e-13, abs=0)


@pytest.mark.parametrize("decision", [((0, 1), (1, 2)), ((0, 0), (1,)),
                                      ((), (0,)), (), ((-1,), (0,)), ((True,), (0,))])
def test_grouped_decision_rejects_invalid_partitions(decision: Any) -> None:
    from nca.ladder import risk

    reading = torch.tensor([0.6, 0.4, 0.0], dtype=torch.float64)
    rung = Rung(constant("partition-validation", (0.6, 0.4, 0.0), 1.0))
    for action in (lambda: risk(reading, decision),
                   lambda: rung.risk(asked(rung.observe, None), decision),
                   lambda: rung.risk(rung.observe_ranked(None), decision),
                   lambda: asked(rung.distribution, asked(rung.observe, None), decision)):
        with pytest.raises(ValueError, match="nonempty partition"):
            action()


def test_grouped_decision_rejects_boolean_indices_after_cached_integer_partition() -> None:
    from nca.ladder import risk

    reading = torch.tensor([0.6, 0.4])
    risk(reading, ((1,), (0,)))
    for decision in (((True,), (0,)), ([True], [0])):
        with pytest.raises(ValueError, match="nonempty partition"):
            risk(reading, decision)


def test_restricted_decision_gets_its_own_temperature() -> None:
    # Among operator-labeled inputs the expert is right 60% of the time,
    # though its output looks sure; the restricted temperature reflects that.
    rung = Rung(constant("op", (0.9, 0.05, 0.03, 0.02), 1.0))
    labels = torch.tensor([0] * 6 + [1] * 4 + [3] * 10)
    rung.calibrate([0] * 20, labels)
    assert rung.risk(asked(rung.observe, 0), range(3)) == pytest.approx(0.4, abs=0.05)
    assert set(rung.temperatures) == {None, (0, 1, 2)}


@dataclass
class Table:
    """An expert reading item ``value`` as row ``value`` of a fixed table."""

    manifest: Manifest
    rows: list[tuple[float, ...]]

    def invoke(self, value: int) -> tuple[float, ...]:
        return self.rows[value]


def test_floors_never_change_answers() -> None:
    """Abstaining early by a floor gives the same answers and abstentions,
    never at greater cost (§22.3)."""
    rng = np.random.default_rng(0)
    contract = Contract(("x",), "dist")
    early_stops = 0
    for _ in range(200):
        n = int(rng.integers(1, 6))
        rungs = ladder([Table(Manifest(f"r{c}", "1.0.0", contract, cost=float(10 ** c)),
                              [tuple(rng.dirichlet([0.3, 0.3, 0.3]).tolist()) for _ in range(n)])
                        for c in range(3)], contract)
        delta = float(rng.choice([0.3, 0.1, 0.01]))
        plain = refine(list(range(n)), [rungs] * n, delta)
        early = refine(list(range(n)), [rungs] * n, delta, additive_floor=True)
        assert early.abstained == plain.abstained and early.cost <= plain.cost
        if not plain.abstained:
            assert early.bound == plain.bound
            assert all(a == b for a, b in zip(early.readings, plain.readings))
        early_stops += early.cost < plain.cost

        def floor(readings: list[torch.Tensor], risk: Any, fixed: frozenset[int]) -> float:
            return sum(risk(i, None) for i in fixed)

        declared = refine(list(range(n)), [rungs] * n, delta, floor=floor)
        assert declared.abstained == plain.abstained and declared.cost == early.cost
    assert early_stops > 0


def test_stopping_rule_only_abstains() -> None:
    contract = Contract(("x",), "dist")
    rungs = ladder([constant("unsure", (0.4, 0.6), 1.0, contract),
                    constant("sure", (0.01, 0.99), 10.0, contract)], contract)
    assert not refine([0, 0], [rungs] * 2, 0.05, stop=lambda state: False).abstained
    stopped = refine([0, 0], [rungs] * 2, 0.05, stop=lambda state: True)
    assert stopped.abstained and stopped.cost == pytest.approx(2.0)


def test_predictive_stopping_handles_zero_and_extreme_targets() -> None:
    from nca.ladder import State, stopping_rule

    state = State(0.1, 0.1, 1.0)
    traces = [([state], False, 2.0)]
    for target in (0.0, 5e-324, float("inf")):
        stop = stopping_rule(traces, target, 0.1)
        assert stop(state)
    # The quotient overflows, but distinct finite logarithmic bins remain distinct.
    near = State(1e-10, 0.1, 1.0)
    far = State(1e308, 0.1, 1.0)
    stop = stopping_rule([([far], False, 2.0)], 5e-324, 0.1)
    assert stop(far) and not stop(near)
    tiny = State(1e-200, 1e-200, 1.0)
    small = State(1e-100, 1e-100, 1.0)
    stop = stopping_rule([([small], False, 2.0)], 5e-324, 0.1)
    assert stop(small) and not stop(tiny)
    # A tie with stopping now continues; positive net reward does too.
    assert not stopping_rule([([state], True, 2.0)], 0.1, 1.0)(state)
    assert not stopping_rule([([state], True, 2.0)], 0.1, 0.5)(state)


def test_predictive_stopping_can_split_by_open_charge() -> None:
    from nca.ladder import State, stopping_rule

    fixed = State(1.0, 0.0, 1.0)
    open_ = State(1.0, 1.0, 1.0)
    unseen = State(1.0, 0.5, 1.0)
    runs = [([fixed], False, 2.0), ([open_], True, 2.0)]
    pooled = stopping_rule(runs, 0.1, 0.4)
    split = stopping_rule(runs, 0.1, 0.4, open_charge=True)
    assert not pooled(fixed) and not pooled(open_)
    assert split(fixed) and not split(open_) and not split(unseen)
    unbounded = State(float("inf"), 1.0, 1.0)
    assert stopping_rule([([unbounded], False, 2.0)], 0.0, 0.4,
                         open_charge=True)(unbounded)
    low = State(float("inf"), 0.1, 1.0)
    high = State(float("inf"), 10.0, 1.0)
    split = stopping_rule([([low], False, 2.0), ([high], True, 2.0)],
                         0.1, 0.4, open_charge=True)
    assert split(low) and not split(high)
    zero = State(float("inf"), 0.0, 1.0)
    tiny = State(float("inf"), 1e-200, 1.0)
    split = stopping_rule([([zero], False, 2.0)], 0.1, 0.4, open_charge=True)
    assert split(zero) and not split(tiny)
    # Distinct subnormal priorities can round to the same quotient.
    subnormal = 1e-320
    adjacent = math.nextafter(subnormal, math.inf)
    low = State(float("inf"), subnormal, 1.0)
    high = State(float("inf"), adjacent, 1.0)
    split = stopping_rule([([low], False, 2.0)], 3.0, 0.4, 1e-5, open_charge=True)
    assert split(low) and not split(high)


@pytest.mark.parametrize("target, weight, width", [(-1, 0.1, 0.25),
                                                    (float("nan"), 0.1, 0.25),
                                                    (0.1, -1, 0.25),
                                                    (0.1, float("inf"), 0.25),
                                                    (0.1, 0.1, 0),
                                                    (0.1, 0.1, float("nan"))])
def test_predictive_stopping_rejects_invalid_parameters(target: Any, weight: Any, width: Any) -> None:
    from nca.ladder import stopping_rule

    with pytest.raises(ValueError):
        stopping_rule([], target, weight, width)


@pytest.mark.parametrize("priorities", [[0.0, 0.0], [0.0, 3.0, 1.0],
                                       [1e308, 1e308], [1e-320, 2e-320]])
def test_risk_allocation_uses_current_bound(priorities: list[float]) -> None:
    # Reuse the same priorities while the current posterior risk changes.
    for bound in (0.0, 0.001, 0.4, 1.0):
        charges = allocate_risk(bound, priorities)
        assert all(c >= 0 for c in charges)
        assert sum(charges) == pytest.approx(bound)
        assert len(charges) == len(priorities)


def test_risk_allocation_accepts_numpy_vectors() -> None:
    priorities = np.array([1.0, 2.0, 3.0], dtype=np.float32)
    assert allocate_risk(0.3, priorities) == pytest.approx([0.05, 0.10, 0.15])
    assert allocate_risk(0.3, np.zeros(2)) == pytest.approx([0.15, 0.15])
    with pytest.raises(ValueError, match="at least one item"):
        allocate_risk(0.3, np.array([], dtype=np.float64))


@pytest.mark.parametrize("bound, priorities", [(float("nan"), [1.0]),
                                               (-0.1, [1.0]), (0.1, []),
                                               (0.1, [-1.0]), (0.1, [float("inf")])])
def test_risk_allocation_rejects_invalid_inputs(bound: float, priorities: list[float]) -> None:
    with pytest.raises(ValueError):
        allocate_risk(bound, priorities)


@pytest.mark.parametrize("package", [ladder_reference, ladder_module])
def test_risk_allocation_covers_bound_as_exact_binary64_sum(package: Any) -> None:
    rng = np.random.default_rng(829)
    cases = [(0.1, [1.0, 1.0, 1.0]),
             (math.nextafter(0.0, 1.0), [1.0, 2.0, 1.0]),
             (np.finfo(float).max, [1.0, 1.0, 1.0])]
    cases.extend((float(rng.random()), rng.random(int(rng.integers(1, 40))).tolist())
                 for _ in range(300))
    for bound, priorities in cases:
        shares = package.allocate_risk(bound, priorities)
        assert all(math.isfinite(share) and share >= 0 for share in shares)
        assert sum(map(Fraction.from_float, shares)) >= Fraction.from_float(bound)


@pytest.mark.parametrize("package", [ladder_reference, ladder_module])
def test_risk_allocation_rejects_priorities_lost_by_binary64_conversion(package: Any) -> None:
    with pytest.raises(ValueError, match="finite and nonnegative"):
        package.allocate_risk(0.1, [Decimal("-1e-1000")])
    with pytest.raises(ValueError, match="finite and nonnegative"):
        package.allocate_risk(0.1, [1.0, float("nan")])


def test_distribution_revision_changes_even_for_identical_readings() -> None:
    from nca.ladder import Distribution

    rungs = [Rung(constant(str(i), (0.4, 0.6), float(i + 1))) for i in range(2)]
    revisions: list[int] = []
    observations: list[torch.Tensor] = []

    def account(readings: Sequence[torch.Tensor],
                risk: Callable[[int, Any], float],
                distribution: Callable[[int, Any], torch.Tensor],
                ) -> dict[int, float]:
        assert isinstance(distribution, Distribution)
        revisions.append(distribution.revision(0))
        observations.append(tensor(readings[0]))
        return {0: 1.0}

    refine([0], [rungs], 0.01, certificate=account)
    assert revisions == [0, 1]
    assert torch.equal(*observations)


def test_risk_shares_match_the_reference() -> None:
    rng = np.random.default_rng(30)
    for _ in range(30):
        priorities = rng.lognormal(0, 100, size=575).tolist()
        actual = allocate_risk(0.2, priorities)
        assert actual == pytest.approx(ladder_reference.allocate_risk(0.2, priorities), abs=1e-15)
        assert sum(actual) == pytest.approx(0.2, abs=1e-15)


@pytest.mark.parametrize("temperature", [0.1, 1.0, 8.0])
def test_grouped_probabilities_match_the_reference(temperature: float) -> None:
    classes = ((0, 2), (1,), (3, 4))
    rung, reference = Rung(None), ladder_reference.Rung(None)
    rung.temperatures[classes] = reference.temperatures[classes] = temperature
    for row in (torch.tensor([0.0, -1000.0, -2.0, -3.0, -10.0]), torch.zeros(5),
                torch.tensor([1000.0, 999.0, -1000.0, 998.0, -999.0])):
        probabilities = asked(rung.distribution, row, classes)
        assert torch.allclose(probabilities, reference.distribution(row, classes), atol=2e-6)
        assert float(probabilities.sum()) == pytest.approx(1.0, abs=1e-7)


def test_grouped_distribution_preserves_gradients() -> None:
    rung = Rung(constant("gradient", (0.2,) * 5, 1.0))
    row = torch.tensor([-1.0, -2.0, -3.0, -4.0, -5.0], requires_grad=True)
    result = asked(rung.distribution, row, ((0, 2), (1,), (3, 4)))
    result[0].backward()
    assert row.grad is not None and torch.isfinite(row.grad).all()
    assert torch.count_nonzero(row.grad) > 0


@pytest.mark.parametrize("classes", [None, ((0,), (1, 2)), ((0, 2), (1,))])
def test_calibrated_risk_uses_top_class_group(classes: Any) -> None:
    rows = [torch.tensor([0.4, 0.3, 0.3]).log(), torch.zeros(3), torch.tensor([0.0, -1000.0, -2.0])]
    actual = [Rung(None).risk(row, classes) for row in rows]
    assert actual == pytest.approx([ladder_reference.Rung(None).risk(row, classes) for row in rows], abs=1e-7)
    if classes == ((0,), (1, 2)):
        assert actual[0] == pytest.approx(0.6, abs=1e-7)


def test_calibrated_risk_preserves_tiny_finite_alternatives(
        ) -> None:
    rung = Rung(constant("tiny", (0.5, 0.5), 1.0))
    assert rung.risk(torch.tensor([0.0, -200.0])) == pytest.approx(math.exp(-200), rel=1e-12, abs=0)
    assert rung.risk(torch.tensor([0.0, -1000.0])) == math.nextafter(0.0, 1.0)
    assert rung.risk(torch.tensor([0.0, -math.inf])) == 0.0
    assert rung.risk(torch.tensor([0.0, -1000.0]), ((0, 1),)) == 0.0
    assert rung.risk(torch.tensor([0.0, -2.0, -math.inf]), ((0, 1), (2,))) == 0.0
    many = torch.tensor([0.0] + [-746.0] * 10, dtype=torch.float64)
    assert rung.risk(many) > math.nextafter(0.0, 1.0)
    rung.temperatures[None] = 0.01
    assert rung.risk(torch.tensor([0.0, -1e308], dtype=torch.float64)) == math.nextafter(0.0, 1.0)


def test_element_certificate_keeps_independent_reading_snapshots() -> None:
    from nca.ladder import Distribution
    from nca.selective import element_certificate

    snapshots: list[list[Any]] = []
    sources: list[object | None] = []
    risk_sources: list[object | None] = []

    class Consumer:
        def certificate(self, readings: list[Any], risk: Any, distribution: Any) -> dict[int, float]:
            snapshots.append(readings)
            sources.append(getattr(distribution, "source", None))
            risk_sources.append(getattr(risk, "source", None))
            return {0: 0.1}

    version = [0]
    callback = element_certificate(Consumer(), [(0, 0)], 1)
    assert callback is not None
    distribution = Distribution(lambda i, d: torch.tensor([0.5, 0.5]), version.__getitem__)
    callback([torch.tensor([0.4, 0.6])], lambda i, d: 0.1, distribution)
    version[0] += 1
    callback([torch.tensor([0.7, 0.3])], lambda i, d: 0.1, distribution)
    assert snapshots[0][0] == pytest.approx((0.4, 0.6))
    assert snapshots[1][0] == pytest.approx((0.7, 0.3))
    assert sources[0] is sources[1] is distribution.source
    # Ordinary callbacks may change values without carrying a revision.
    def plain(i: int, d: Any) -> torch.Tensor:
        return torch.tensor([0.5, 0.5])
    callback([torch.tensor([0.2, 0.8])], lambda i, d: 0.1, plain)
    callback([torch.tensor([0.7, 0.3])], lambda i, d: 0.1, distribution)
    assert snapshots[-1][0] == pytest.approx((0.7, 0.3))
    replacement = Distribution(lambda i, d: torch.tensor([0.5, 0.5]), lambda i: version[0])
    callback([torch.tensor([0.9, 0.1])], lambda i, d: 0.1, replacement)
    assert snapshots[-1][0] == pytest.approx((0.9, 0.1))
    assert sources[-1] is replacement.source
    def risk(i: int, decision: Any) -> float:
        return 0.1
    callback([torch.tensor([0.9, 0.1])], risk, replacement)
    callback([torch.tensor([0.9, 0.1])], risk, replacement)
    assert risk_sources[-1] is risk_sources[-2] is risk


def test_element_floor_maps_current_readings_and_fixed_items() -> None:
    from nca.selective import element_floor

    observed: list[Any] = []

    class Consumer:
        def floor(self, readings: list[Any], risk: Any, fixed: frozenset[int]) -> float:
            observed.append((readings, fixed))
            return sum(risk(i, None) for i in fixed)

    floor = element_floor(Consumer(), [(1, 0), (3, 0)], 4)
    assert floor is not None
    readings = [torch.tensor([0.4, 0.6]), torch.tensor([0.7, 0.3])]
    result = floor(readings, lambda i, d: (i + 1) * 0.1, frozenset({1}))
    assert result == pytest.approx(0.2)
    assert observed[0][1] == frozenset({3})
    assert observed[0][0][0] is None
    assert observed[0][0][1] == pytest.approx((0.4, 0.6))
    assert observed[0][0][3] == pytest.approx((0.7, 0.3))
    readings[1] = torch.tensor([0.2, 0.8])
    floor(readings, lambda i, d: 0.1, frozenset({1}))
    assert observed[-1][0][3] == pytest.approx((0.2, 0.8))
    assert observed[0][0][3] == pytest.approx((0.7, 0.3))


def test_certification_budget_obstruction() -> None:
    from nca.ladder import certification_possible, certify

    assert not certification_possible(44, 0.05, 0.1)
    assert certification_possible(45, 0.05, 0.1)
    assert not certification_possible(229, 0.01, 0.1)
    assert certification_possible(230, 0.01, 0.1)
    assert not certification_possible(0, 0.05, 0.1)
    for answered in range(21):
        for wrong in range(answered + 1):
            assert certify([(answered, wrong)], 0.05, 0.1) == []


def test_shared_refinement_trace_matches_independent_thresholds() -> None:
    rungs = [Rung(constant(str(i), output, float(i + 1))) for i, output in
             enumerate(((0.4, 0.6), (0.1, 0.9), (0.001, 0.999)))]
    states: list[Any] = []
    strict = refine([0, 0], [rungs, rungs], 0.001, observe=states.append)
    assert strict.abstained  # Include exhaustion, not only a successful strict run.
    for target in (0.001, 0.01, 0.2, 0.6, 0.9):
        shared = next((state for state in states if state.bound <= target), states[-1])
        independent = refine([0, 0], [rungs, rungs], target)
        assert shared.bound == independent.bound
        assert shared.cost == independent.cost
        assert all(a == b for a, b in zip(shared.readings, independent.readings))
    assert states[0].cost == 2.0
    assert torch.allclose(tensor(states[0].readings[0]), torch.tensor([0.4, 0.6], dtype=torch.float64))
    assert states[0].readings is not states[-1].readings


def test_solve_many_matches_independent_answers_and_costs() -> None:
    from nca.ladder import charge_per_cost
    from nca.selective import solve_many

    cheap = constant("cheap", (0.4, 0.6), 1.0, Contract(("ch",), "dist"))
    strong = constant("strong", (0.001, 0.999), 3.0, Contract(("ch",), "dist"))
    route = plan_stable([Splitter(), Joiner(), Argmax(), cheap, strong], ("text",), "out")
    assert route is not None
    ladders = {"dist": [Rung(cheap), Rung(strong)]}
    targets = [0.9, 0.01, 0.0001, 0.2, 0.9]
    shared = solve_many(route, ladders, "abcd", targets)
    assert shared == [solve(route, ladders, "abcd", delta) for delta in targets]
    assert solve_many(route, ladders, "abcd", targets, priority=charge_per_cost) == [
        solve(route, ladders, "abcd", delta, priority=charge_per_cost) for delta in targets]
    assert shared[0].cost < shared[1].cost
    assert shared[2].abstained
    assert solve_many(route, ladders, "abcd", []) == []
    assert solve_many(route, ladders, "", targets) == [
        solve(route, ladders, "", delta) for delta in targets]
    with pytest.raises(ValueError):
        solve_many(route, ladders, "abcd", [float("nan")])


@pytest.mark.parametrize("floors", [False, True])
def test_solve_stops_matches_independent_policies(floors: bool) -> None:
    from nca.ladder import charge_per_cost
    from nca.selective import solve_stops

    cheap = constant("cheap", (0.4, 0.6), 1.0, Contract(("ch",), "dist"))
    strong = constant("strong", (0.001, 0.999), 3.0, Contract(("ch",), "dist"))
    route = plan_stable([Splitter(), Joiner(), Argmax(), cheap, strong], ("text",), "out")
    assert route is not None
    ladders = {"dist": [Rung(cheap), Rung(strong)]}
    policies = [None, lambda state: state.cost >= 4, lambda state: state.cost >= 7,
                lambda state: False, lambda state: True]
    for text in ("abcd", ""):
        shared = solve_stops(route, ladders, text, 0.01, policies, floors=floors)
        assert shared == [solve(route, ladders, text, 0.01, floors=floors, stop=policy)
                          for policy in policies]
        assert solve_stops(route, ladders, text, 0.01, policies, floors=floors,
                           priority=charge_per_cost) == [
            solve(route, ladders, text, 0.01, floors=floors, stop=policy,
                  priority=charge_per_cost) for policy in policies]
        stopped = policies[1:3]
        assert solve_stops(route, ladders, text, 0.01, stopped, floors=floors) == [
            solve(route, ladders, text, 0.01, floors=floors, stop=policy) for policy in stopped]
    assert solve_stops(route, ladders, "abcd", 0.01, []) == []


def test_solve_stops_preserves_certificate_and_floor_endpoints() -> None:
    from nca.selective import solve_stops

    class Consumer:
        manifest = Manifest("certified", "1.0.0", Contract(("seq[dist]",), "out"))

        def certificate(self, readings: Any, risk: Any, distribution: Any) -> Any:
            return {i: risk(i, None) for i in range(len(readings))}

        def floor(self, readings: Any, risk: Any, fixed: Any) -> Any:
            return sum(risk(i, None) for i in fixed)

        def invoke(self, readings: Any) -> Any:
            return tuple(int(np.argmax(row)) for row in readings)

    cheap = constant("cheap-cert", (0.4, 0.6), 1.0, Contract(("ch",), "dist"))
    strong = constant("strong-cert", (0.1, 0.9), 3.0, Contract(("ch",), "dist"))
    route = plan_stable([Splitter(), Consumer(), cheap, strong], ("text",), "out")
    assert route is not None
    ladders = {"dist": [Rung(cheap), Rung(strong)]}
    policies = [None, lambda state: state.cost >= 4, lambda state: state.cost >= 7]
    for target in (0.01, 0.4, 1.0):
        shared = solve_stops(route, ladders, "abcd", target, policies, floors=True)
        assert shared == [solve(route, ladders, "abcd", target, floors=True, stop=policy)
                          for policy in policies]


def test_ranked_consumer_uses_same_order_for_answer_and_certificate() -> None:
    from nca.selective import solve_many

    class Consumer:
        manifest = Manifest("ranked-consumer", "1", Contract(("seq[dist]",), "out"))
        ranked_readings = True

        def certificate(self, readings: Any, risk: Any, distribution: Any) -> Any:
            assert readings[0].top([1, 2, 3]) == 2
            return {0: risk(0, ((1, 3), (2,)))}

        def invoke(self, readings: Any) -> Any:
            return readings[0].top([1, 2, 3])

    low = 1e-300
    reader = constant("ranked-reader", (1.0, low, math.nextafter(low, math.inf), 1e-301),
                      1.0, Contract(("ch",), "dist"))
    route = plan_stable([Splitter(), reader, Consumer()], ("text",), "out")
    assert route is not None
    answers = solve_many(route, {"dist": [Rung(reader)]}, "a", [0.5, 0.53])
    assert [answer.value for answer in answers] == [2, 2]
    assert [answer.abstained for answer in answers] == [True, False]
    assert answers[1].bound == pytest.approx(11 / 21, abs=1e-14)


def test_ranked_shared_paths_keep_each_observation_snapshot() -> None:
    from nca.selective import solve_many, solve_stops

    class Consumer:
        manifest = Manifest("ranked-snapshot-consumer", "1", Contract(("seq[dist]",), "out"))
        ranked_readings = True

        def certificate(self, readings: Any, risk: Any, distribution: Any) -> Any:
            return {0: risk(0, ((1, 3), (2,)))}

        def invoke(self, readings: Any) -> Any:
            return readings[0].top([1, 2, 3])

    low = 1e-300
    high = math.nextafter(low, math.inf)
    contract = Contract(("ch",), "dist")
    first = constant("ranked-first", (1.0, high, low, 1e-301), 1.0, contract)
    second = constant("ranked-second", (1.0, low, high, 1e-301), 2.0, contract)
    route = plan_stable([Splitter(), first, second, Consumer()], ("text",), "out")
    assert route is not None
    ladders = {"dist": [Rung(first), Rung(second)]}
    shared = solve_many(route, ladders, "a", [0.5, 0.45])
    assert [answer.value for answer in shared] == [1, 2]
    assert [answer.cost for answer in shared] == [1.0, 3.0]
    assert [answer.abstained for answer in shared] == [False, True]
    assert shared == [solve(route, ladders, "a", target) for target in (0.5, 0.45)]
    stops = [lambda state: True, None]
    shared_stops = solve_stops(route, ladders, "a", 0.45, stops)
    assert [answer.value for answer in shared_stops] == [1, 2]
    assert shared_stops == [solve(route, ladders, "a", 0.45, stop=stop) for stop in stops]


def test_ranked_fuser_and_legacy_fuser_match_their_risk_decisions() -> None:
    class Fuser:
        manifest = Manifest("ranked-fuser", "1", Contract(("dist",), "read"))
        ranked_readings = True

        def decision_classes(self, index: Any, demand: Any) -> Any:
            return ((1, 3), (2,))

        def invoke(self, reading: Any) -> Any:
            return reading.top([1, 3, 2])

    class LegacyFuser(Fuser):
        ranked_readings = False

        def invoke(self, reading: Any) -> Any:
            return max((1, 3, 2), key=reading.__getitem__)

    low = 1e-300
    reader = constant("fused-ranked-reader", (1.0, low, math.nextafter(low, math.inf), 1e-301),
                      1.0, Contract(("ch",), "dist"))
    ladders = {"dist": [Rung(reader)]}
    ranked = plan_stable([Splitter(), reader, Fuser(), Joiner()], ("text",), "out")
    legacy = plan_stable([Splitter(), reader, LegacyFuser(), Joiner()], ("text",), "out")
    assert ranked is not None and legacy is not None
    selected = solve(ranked, ladders, "a", 0.5)
    old = solve(legacy, ladders, "a", 0.5)
    assert selected.value == (2,) and selected.abstained
    assert selected.bound == pytest.approx(11 / 21, abs=1e-14)
    assert old.value == (1,) and not old.abstained
    assert old.bound == pytest.approx(10 / 21, abs=1e-14)


def test_extreme_temperature_preserves_tied_calibrated_readings() -> None:
    rung = Rung(constant("cold-equal", (0.5, 0.5), 1.0))
    decision = ((0,), (1,))
    rung.temperatures[None] = math.ulp(0.0)
    rung.temperatures[ladder_module.decision_key(decision)] = math.ulp(0.0)
    observation = rung.observe_ranked(None)
    for value in (observation, observation.logits, tensor(observation.logits).float()):
        assert asked(rung.reading, value).tolist() == [0.5, 0.5]
        assert asked(rung.distribution, value, decision).tolist() == [0.5, 0.5]
        assert rung.risk(value, decision) == 0.5


@pytest.mark.parametrize("decision", [None, ((0,), (1,))])
@pytest.mark.parametrize("temperature", [0.0, -1.0, math.inf, math.nan])
def test_ranked_distribution_rejects_invalid_temperature(decision: Any, temperature: Any) -> None:
    from nca.ladder import decision_key

    rung = Rung(constant("bad-distribution-temperature", (0.4, 0.6), 1.0))
    observation = rung.observe_ranked(None)
    rung.temperatures[decision_key(decision)] = temperature
    with pytest.raises(ValueError, match="requires a positive finite temperature"):
        asked(rung.distribution, observation, decision)


@pytest.mark.parametrize("temperature", [0.0, -1.0, math.inf, math.nan])
def test_calibration_paths_reject_invalid_temperature(temperature: Any) -> None:
    rung = Rung(constant("invalid-temperature", (0.4, 0.6), 1.0))
    ranked = rung.observe_ranked(None)
    decision = ((0,), (1,))
    rung.temperatures[None] = temperature
    rung.temperatures[ladder_module.decision_key(decision)] = temperature
    for observation in (ranked, ranked.logits):
        for call in (lambda: asked(rung.reading, observation),
                     lambda: rung.risk(observation),
                     lambda: rung.risk(observation, decision, reading=torch.tensor([0.4, 0.6])),
                     lambda: asked(rung.distribution, observation),
                     lambda: asked(rung.distribution, observation, decision),
                     lambda: asked(rung.log_distribution, observation),
                     lambda: asked(rung.log_distribution, observation, decision)):
            with pytest.raises(ValueError, match="positive finite temperature"):
                call()


@pytest.mark.parametrize("case", ["empty_full", "empty_restricted", "nan", "positive_inf"])
def test_calibration_rejects_undefined_decision_mass(case: str) -> None:
    rung = Rung(constant("undefined-decision", (0.3, 0.3, 0.4), 1.0))
    decision = None if case == "empty_full" else ((1,), (2,))
    values = {
        "empty_full": [-math.inf, -math.inf, -math.inf],
        "empty_restricted": [0.0, -math.inf, -math.inf],
        "nan": [0.0, math.nan, -1.0],
        "positive_inf": [0.0, math.inf, -1.0],
    }[case]
    logits = torch.tensor(values, dtype=torch.float64)
    ranked = ladder_module.RankedObservation(logits, (1.0, 0.5, 0.25))
    for observation in (logits, ranked):
        for call in (lambda: rung.risk(observation, decision),
                     lambda: asked(rung.distribution, observation, decision),
                     lambda: asked(rung.log_distribution, observation, decision)):
            with pytest.raises(ValueError, match="positive mass"):
                call()
        if decision is None:
            with pytest.raises(ValueError, match="positive mass"):
                asked(rung.reading, observation)


def test_calibration_allows_zero_mass_entries_when_decision_has_mass() -> None:
    rung = Rung(constant("partly-empty-decision", (0.3, 0.3, 0.4), 1.0))
    logits = torch.tensor([0.0, -math.inf, -2.0], dtype=torch.float64)
    decision = ((1,), (2,))
    assert rung.risk(logits, decision) == 0.0
    assert asked(rung.distribution, logits, decision).tolist() == [0.0, 1.0]
    assert asked(rung.log_distribution, logits, decision).tolist() == [-math.inf, 0.0]


@pytest.mark.parametrize("dtype,scale", [(torch.float32, 3e38), (torch.float64, 1e308)])
def test_calibration_rescales_before_overflow(dtype: Any, scale: float) -> None:
    rung = Rung(constant("extreme-scale", (0.5, 0.5), 1.0))
    rung.temperatures[None] = scale
    decision = ((0,), (1,))
    rung.temperatures[decision] = scale
    logits = torch.tensor([scale, -scale], dtype=dtype)
    expected = torch.softmax(torch.tensor([1.0, -1.0], dtype=torch.float64), dim=0)
    assert torch.allclose(asked(rung.reading, logits).double(), expected, atol=1e-7)
    assert torch.allclose(asked(rung.distribution, logits, decision).double(), expected, atol=1e-7)
    assert torch.allclose(asked(rung.log_distribution, logits, decision), expected.log(), atol=1e-7)
    assert rung.risk(logits, decision) == pytest.approx(expected[1].item(), abs=1e-7)


def test_calibration_overflow_rescaling_preserves_gradients() -> None:
    rung = Rung(constant("extreme-gradient", (0.5, 0.5), 1.0))
    rung.temperatures[None] = 1e308
    logits = torch.tensor([1e308, -1e308], dtype=torch.float64, requires_grad=True)
    probability = asked(rung.reading, logits)[0]
    probability.backward()
    expected = probability.item() * (1 - probability.item()) / 1e308
    assert logits.grad is not None
    assert logits.grad[0].item() == pytest.approx(expected, rel=1e-12, abs=0)
    assert logits.grad[1].item() == pytest.approx(-expected, rel=1e-12, abs=0)


@pytest.mark.parametrize("dtype,scale,temperature", [
    (torch.float16, 60000.0, 200000.0),
    (torch.float32, 3e38, 1e39),
])
def test_calibration_temperature_above_dtype_range(dtype: Any, scale: float, temperature: float) -> None:
    rung = Rung(constant("large-temperature", (0.5, 0.5), 1.0))
    decision = ((0,), (1,))
    rung.temperatures[None] = temperature
    rung.temperatures[decision] = temperature
    logits = torch.tensor([scale, -scale], dtype=dtype)
    expected = torch.softmax(logits.double() / temperature, dim=0)
    tolerance = 5e-4 if dtype == torch.float16 else 1e-7
    assert torch.allclose(asked(rung.reading, logits).double(), expected, atol=tolerance)
    assert torch.allclose(asked(rung.distribution, logits, decision).double(), expected, atol=tolerance)
    assert torch.allclose(asked(rung.log_distribution, logits, decision), expected.log(), atol=1e-7)
    assert rung.risk(logits, decision) == pytest.approx(expected[1].item(), abs=tolerance)


def test_calibration_large_temperature_keeps_float32_gradients() -> None:
    rung = Rung(constant("large-temperature-gradient", (0.5, 0.5), 1.0))
    rung.temperatures[None] = 1e39
    logits = torch.tensor([3e38, -3e38], dtype=torch.float32, requires_grad=True)
    asked(rung.reading, logits)[0].backward()
    expected = torch.softmax(logits.detach().double() / 1e39, dim=0)
    expected_gradient = (expected[0] * expected[1] / 1e39).item()
    assert logits.grad is not None
    assert logits.grad[0].item() == pytest.approx(expected_gradient, rel=1e-5, abs=0)
    assert logits.grad[1].item() == pytest.approx(-expected_gradient, rel=1e-5, abs=0)


def test_legacy_risk_follows_numerical_reading_when_temperature_merges_order() -> None:
    rung = Rung(constant("warm-tie", (1.0, 2.0, 1.0), 1.0))
    rung.temperatures[None] = 1e308
    observed = asked(rung.observe, None)
    reading = asked(rung.reading, observed)
    assert reading.tolist() == [1 / 3] * 3
    groups = ((0,), (1, 2))
    assert rung.risk(observed, groups) == pytest.approx(0.75)
    assert rung.risk(observed, groups, reading=reading) == pytest.approx(0.75)


def test_legacy_consumer_does_not_understate_risk_after_reading_tie() -> None:
    class Consumer:
        manifest = Manifest("warm-consumer", "1", Contract(("seq[dist]",), "out"))

        def certificate(self, readings: Any, risk: Any, distribution: Any) -> Any:
            return {0: risk(0, ((0,), (1, 2)))}

        def invoke(self, readings: Any) -> Any:
            return max(range(3), key=readings[0].__getitem__)

    reader = constant("warm-reader", (1.0, 2.0, 1.0), 1.0, Contract(("ch",), "dist"))
    rung = Rung(reader)
    rung.temperatures[None] = 1e308
    route = plan_stable([Splitter(), reader, Consumer()], ("text",), "out")
    assert route is not None
    answer = solve(route, {"dist": [rung]}, "a", 0.5)
    assert answer.value == 0
    assert answer.bound == pytest.approx(0.75)
    assert answer.abstained


def test_risk_from_reading_matches_the_reference_for_restricted_ties() -> None:
    rng = np.random.default_rng(481)
    decisions = (None, ((4, 2), (0,), (3, 1)), ((0,), (1, 2, 3, 4)))
    for temperature in (0.01, 1.0, 1e308):
        for _ in range(12):
            expert = constant("reading-risk", tuple(rng.uniform(0.01, 1.0, size=5)), 1.0)
            found, sought = Rung(expert), ladder_reference.Rung(expert)
            found.temperatures[None] = sought.temperatures[None] = temperature
            for decision in decisions:
                assert found.risk(asked(found.observe, None), decision) == pytest.approx(
                    sought.risk(asked(sought.observe, None), decision), rel=1e-13, abs=1e-15)
                assert found.risk(found.observe_ranked(None), decision) == pytest.approx(
                    sought.risk(sought.observe_ranked(None), decision), rel=1e-13, abs=1e-15)


def test_unrestricted_risk_accepts_noncontiguous_readings() -> None:
    logits = torch.tensor([-3.0, 9.0, -1.0, 9.0], dtype=torch.float64)[::2]
    reading = torch.tensor([0.4, 9.0, 0.6, 9.0], dtype=torch.float64)[::2]
    assert not logits.is_contiguous() and not reading.is_contiguous()
    assert Rung(None).risk(logits, reading=reading) == pytest.approx(
        ladder_reference.Rung(None).risk(logits, reading=reading))
    with pytest.raises(ValueError, match="finite.*nonnegative"):
        Rung(None).risk(logits, reading=torch.tensor([0.5, math.nan]))


@pytest.mark.parametrize("bad", [float('nan'), float('inf'), float('-inf'), -0.1])
def test_reused_risk_reading_rejects_invalid_values(bad: Any) -> None:
    rung = Rung(constant("invalid-cached-reading", (0.3, 0.7), 1.0))
    logits = torch.tensor([0.0, 1.0], dtype=torch.float64)
    for reading in (torch.tensor([0.5, bad]), torch.tensor([bad, 0.5])):
        with pytest.raises(ValueError, match="finite.*nonnegative"):
            rung.risk(logits, reading=reading)
    with pytest.raises(ValueError, match="shape"):
        rung.risk(logits, reading=torch.tensor([1.0]))
    with pytest.raises(ValueError, match="finite.*nonnegative"):
        rung.risk(logits, reading=torch.tensor([0.5 + 1j, 0.5]))


def test_reused_risk_reading_allows_zero_mass_restricted_ties() -> None:
    rung = Rung(constant("zero-cached-reading", (0.3, 0.3, 0.4), 1.0))
    logits = torch.tensor([0.0, -1000.0, -1001.0], dtype=torch.float64)
    reading = torch.tensor([1.0, 0.0, 0.0], dtype=torch.float64)
    assert rung.risk(logits, ((1,), (2,)), reading=reading) == pytest.approx(1 / (1 + math.e))


@pytest.mark.parametrize("dtype", [torch.bool, torch.uint64, torch.int64])
def test_reused_integer_reading_matches_floating_reading(dtype: Any) -> None:
    logits = torch.tensor([0.0, -1000.0], dtype=torch.float64)
    rung = Rung(None)
    assert asked(rung.reading, logits).tolist() == [1.0, 0.0]
    reading = torch.tensor([1, 0], dtype=dtype)
    assert rung.risk(logits, reading=reading) == rung.risk(logits)

    class IntegerReadingRung(Rung):
        def reading(self, log: Any) -> Any:
            return reading

    assert IntegerReadingRung(None).risk(logits) == rung.risk(logits)


def test_reused_risk_rejects_quantized_reading() -> None:
    import warnings

    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        reading = torch.quantize_per_tensor(torch.tensor([1.0, 0.0]), 0.1, 0, torch.quint8)
    with pytest.raises(ValueError, match="finite.*nonnegative"):
        Rung(None).risk(torch.tensor([0.0, -1000.0]), reading=reading)
    with pytest.raises(ValueError, match="finite.*nonnegative"):
        Rung(None).risk(torch.tensor([0.0, -1000.0]), reading=torch.tensor([1 + 2j, 0j]))


@pytest.mark.parametrize("scale", [1e-320, 1.0, 1e308])
def test_decision_risk_is_invariant_to_weight_scale(scale: float) -> None:
    weights = torch.tensor([scale, scale, 0.0], dtype=torch.float64)
    assert ladder_module.risk(weights) == pytest.approx(0.5)
    assert ladder_module.risk(weights, ((0, 2), (1,))) == pytest.approx(0.5)


def test_decision_risk_retains_small_summed_tail_when_total_overflows() -> None:
    weights = torch.tensor([1e308, 1e308] + [1e-16] * 100, dtype=torch.float64)
    decision = ((0, 1), tuple(range(2, 102)))
    value = ladder_module.risk(weights, decision)
    assert value > 0.0
    assert value == pytest.approx(5e-323, abs=1e-323)


def test_decision_risk_preserves_positive_alternatives() -> None:
    half = torch.tensor([60000.0, 0.001], dtype=torch.float16)
    expected = half[1].item() / (half[0].item() + half[1].item())
    assert ladder_module.risk(half) == pytest.approx(expected, rel=1e-12)
    extreme = torch.tensor([1e308, math.nextafter(0.0, 1.0)], dtype=torch.float64)
    assert ladder_module.risk(extreme) == math.nextafter(0.0, 1.0)
    assert ladder_module.risk(torch.tensor([1.0, 0.0], dtype=torch.float64)) == 0.0


@pytest.mark.parametrize("device", ["mps", "cuda"])
def test_accelerator_decision_risk_preserves_half_precision_tail(device: str) -> None:
    from nca.ladder import risk

    available = (torch.backends.mps.is_available() if device == "mps" else torch.cuda.is_available())
    if not available:
        pytest.skip(f"{device} is unavailable")
    weights = torch.tensor([60000.0, 0.001], dtype=torch.float16, device=device)
    expected = weights[1].item() / (weights[0].item() + weights[1].item())
    assert risk(weights) == pytest.approx(expected, rel=1e-6)


@pytest.mark.parametrize("weights", [[0.0, 0.0], [-1.0, 2.0], [float('nan'), 1.0], [float('inf'), 1.0]])
def test_decision_risk_rejects_invalid_weights(weights: Any) -> None:
    with pytest.raises(ValueError, match="positive mass"):
        ladder_module.risk(torch.tensor(weights, dtype=torch.float64))


@pytest.mark.parametrize("dtype,large", [(torch.int64, 2**60), (torch.uint64, 2**63)])
def test_decision_risk_selects_large_integers_before_float_conversion(
        dtype: Any, large: Any) -> None:
    weights = torch.tensor([large, large + 1, large // 2], dtype=dtype)
    assert ladder_module.risk(weights, ((0, 2), (1,))) == pytest.approx(0.6)
    assert ladder_module.risk(weights, ((1,), (0, 2))) == pytest.approx(0.6)


def test_decision_risk_rejects_complex_and_quantized_weights() -> None:
    import warnings

    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        quantized = torch.quantize_per_tensor(torch.tensor([0.5, 0.5]), 0.1, 0, torch.quint8)
    for weights in (torch.tensor([1 + 2j, 1 + 0j]), quantized):
        with pytest.raises(ValueError, match="real numeric"):
            ladder_module.risk(weights)


def test_decision_accepts_nonbuiltin_integral_indices_without_cache_aliasing() -> None:
    from nca.ladder import decision_key, risk

    reading = torch.tensor([0.6, 0.3, 0.1], dtype=torch.float64)
    decision = (np.int64(0), (np.int32(1), np.int64(2)))
    assert decision_key(decision) == (0, (1, 2))
    assert risk(reading, decision) == pytest.approx(0.4)
    for invalid in ((np.bool_(True),), ((np.float64(1),),)):
        with pytest.raises(ValueError, match="nonempty partition"):
            decision_key(invalid)


def test_restricted_risk_tracks_mutated_decisions() -> None:
    rung = Rung(constant("changing-decision", (0.6, 0.3, 0.1), 1.0))
    observation = rung.observe_ranked(None)
    decision = [[0], [1]]
    first = rung.risk(observation, decision)
    decision[1].append(2)
    second = rung.risk(observation, decision)
    assert first == pytest.approx(1 / 3)
    assert second == pytest.approx(0.4)


def test_refinement_reuses_current_rung_account_and_refreshes_after_climb() -> None:
    class CountingRung(Rung):
        risk_calls = 0
        distribution_calls = 0

        def risk(self, log: Any, classes: Any=None, *, reading: Any=None) -> Any:
            self.risk_calls += 1
            return super().risk(log, classes, reading=reading)

        def distribution(self, log: Any, classes: Any=None) -> Any:
            self.distribution_calls += 1
            return super().distribution(log, classes)

    low = CountingRung(constant("cache-low", (0.5, 0.5), 1.0))
    high = CountingRung(constant("cache-high", (0.99, 0.01), 2.0))
    seen = []

    def certificate(readings: Any, risk: Any, distribution: Any) -> Any:
        first = risk(0, None)
        assert risk(0, None) == first
        assert distribution(0, None) is distribution(0, None)
        for decision in ((0,), (1,)):
            assert risk(0, decision) == risk(0, decision)
            assert distribution(0, decision) is distribution(0, decision)
        assert risk(0, None) == first
        seen.append(first)
        return {0: first}

    result = refine([0], [[low, high]], 0.1, certificate=certificate)
    assert seen == pytest.approx([0.5, 0.01])
    assert not result.abstained and result.cost == 3.0
    assert [(r.risk_calls, r.distribution_calls) for r in (low, high)] == [(3, 3), (3, 3)]


@pytest.mark.parametrize("ranked", [False, True])
@pytest.mark.parametrize("decision", [None, ((0, 2), (1, 3))])
@pytest.mark.parametrize("heterogeneous", [False, True])
def test_refinement_matches_the_reference_on_many_items(ranked: bool, decision: Any, heterogeneous: bool) -> None:
    def run(package: Any) -> Any:
        low = package.Rung(constant("batch-low", (0.3, 0.1, 0.4, 0.2), 1.0))
        high = package.Rung(constant("batch-high", (0.97, 0.01, 0.01, 0.01), 2.0))
        other = package.Rung(constant("batch-other", (0.2, 0.2, 0.15, 0.45), 1.0))
        ladders = [[low if i % 2 else package.Rung(other.module) if heterogeneous else other, high]
                   for i in range(40)]
        trace: list[Any] = []
        snapshots: list[Any] = []
        result = package.refine(list(range(40)), ladders, 8.0, classes=[decision] * 40,
                                ranked=ranked, trace=trace, observe=snapshots.append)
        return [(s.cost, pytest.approx(s.bound, rel=1e-13), s.abstained, s.available, [r.tolist() for r in s.readings])
                for s in (*snapshots, result)], [(s.cost, pytest.approx(s.bound, rel=1e-13)) for s in trace]

    def plain(run: Any) -> Any:
        states, trace = run
        return ([(cost, bound.expected, *rest) for cost, bound, *rest in states],
                [(cost, bound.expected) for cost, bound in trace])

    expected, actual = run(ladder_reference), plain(run(ladder_module))
    assert [s[:4] for s in actual[0]] == [s[:4] for s in expected[0]] and actual[1] == expected[1]
    for found, sought in zip(actual[0], expected[0]):
        np.testing.assert_allclose(found[4], sought[4], rtol=1e-13)


def test_batched_default_account_preserves_custom_risk() -> None:
    class CustomRung(Rung):
        def risk(self, log: Any, classes: Any=None, *, reading: Any=None) -> Any:
            return 0.125

    rung = CustomRung(constant("custom-batch", (0.5, 0.5), 1.0))
    result = refine(list(range(32)), [[rung]] * 32, math.inf)
    assert result.bound == 4.0


def test_batched_refinement_preserves_ranked_selection_after_log_tie() -> None:
    low = 1e-300
    high = math.nextafter(low, math.inf)
    rung = Rung(constant("ranked-refinement-tie", (1.0, low, high, 1e-301), 1.0))
    decision = ((1, 3), (2,))
    observation = rung.observe_ranked(None)
    assert observation.logits[1] == observation.logits[2]
    risk = rung.risk(observation, decision)
    values = [None] * 16
    ladders = [[rung]] * len(values)
    ranked = refine(values, ladders, math.inf, classes=[decision] * 16, ranked=True)
    numerical = refine(values, ladders, math.inf, classes=[decision] * 16)
    assert ranked.bound == ladder_module._upper_sum([risk] * len(values))
    assert ranked.bound != numerical.bound
    group_masses = asked(rung.distribution, observation.logits, decision)
    assert abs(ranked.bound - numerical.bound) / len(values) == pytest.approx(
        abs(float(group_masses[0] - group_masses[1])), abs=1e-14)


def test_batched_default_account_leaves_missing_calibration_unavailable() -> None:
    low = Rung(constant("batch-uncalibrated-decision", (0.5, 0.3, 0.2), 1.0))
    low.held_out = (torch.zeros((1, 3), dtype=torch.float64), torch.tensor([2]))
    high = Rung(constant("batch-calibrated-decision", (0.9, 0.09, 0.01), 2.0))
    result = refine(list(range(16)), [[low, high]] * 16, math.inf,
                    classes=[(0, 1)] * 16)
    assert result.available and not result.abstained
    assert result.cost == 48.0


def test_decision_tuple_with_mutable_groups_is_not_stale() -> None:
    from nca.ladder import decision_key

    group = [0]
    decision = (group, [1])
    assert decision_key(decision) == ((0,), (1,))
    group.append(2)
    assert decision_key(decision) == ((0, 2), (1,))
    group.append(True)
    with pytest.raises(ValueError, match="nonempty partition"):
        decision_key(decision)


@pytest.mark.parametrize("ranked", [False, True])
@pytest.mark.parametrize("with_floor", [False, True])
@pytest.mark.parametrize("with_stop", [False, True])
def test_incremental_default_account_matches_explicit_decisions(ranked: bool, with_floor: bool, with_stop: bool) -> None:
    from nca.ladder import charge_per_cost

    low = Rung(constant("incremental-low", (0.55, 0.45), 1.0))
    high = Rung(constant("incremental-high", (0.98, 0.02), 2.0))
    ladders = [[low, high]] * 5
    floor = (lambda readings, risk, fixed: sum(risk(i, None) for i in fixed)) if with_floor else None
    stop = (lambda state: state.cost >= 9.0) if with_stop else None

    def run(classes: Any) -> Any:
        snapshots, trace = [], []
        result = refine([0] * 5, ladders, 0.01, classes=classes, floor=floor,
                        stop=stop, trace=trace, observe=snapshots.append,
                        priority=charge_per_cost, ranked=ranked)
        states = [(s.cost, s.bound, s.abstained, s.available,
                   [reading.tolist() for reading in s.readings]) for s in snapshots]
        return result.cost, result.bound, result.abstained, states, trace

    assert run(None) == run([[0, 1] for _ in range(5)])


@pytest.mark.parametrize("classes,ladders", [([None], 2), ([None] * 3, 2), (None, 1), (None, 3)])
def test_refinement_rejects_mismatched_inputs_before_invocation(classes: Any, ladders: int) -> None:
    class CountingExpert:
        manifest = Manifest("length-validation", "1", Contract(("x",), "dist"))
        calls = 0

        def invoke(self, value: Any) -> Any:
            self.calls += 1
            return (0.5, 0.5)

    expert = CountingExpert()
    rung = Rung(expert)
    with pytest.raises(ValueError, match="one decision per value|one nonempty ladder per value"):
        refine([0, 0], [[rung]] * ladders, 0.5, classes=classes)
    assert expert.calls == 0


def test_refinement_rejects_empty_ladder_before_invocation() -> None:
    rung = Rung(constant("present", (0.5, 0.5), 1.0))
    with pytest.raises(ValueError, match="one nonempty ladder per value"):
        refine([0, 0], [[rung], []], 0.5)


@pytest.mark.parametrize("decision", [(0, 1), range(2), ((0,), (1,))])
def test_incremental_fixed_decisions_match_mutable_reference(decision: Any) -> None:
    low = Rung(constant("fixed-low", (0.55, 0.45), 1.0))
    high = Rung(constant("fixed-high", (0.9, 0.1), 2.0))
    ladders = [[low, high]] * 4

    def run(decisions: Any) -> Any:
        trace = []
        result = refine([0] * 4, ladders, 0.01, classes=decisions, trace=trace)
        return result.cost, result.bound, result.abstained, trace

    assert run([decision] * 4) == run([list(decision) for _ in range(4)])


def test_refinement_rechecks_mutable_decision_after_observer_change() -> None:
    low = Rung(constant("mutable-low", (0.5, 0.5), 1.0))
    high = Rung(constant("mutable-high", (0.9, 0.1), 2.0))
    mutable = [0]
    bounds = []

    def observe(state: Any) -> Any:
        bounds.append(state.bound)
        if len(bounds) == 1:
            mutable.append(1)

    refine([0, 0], [[low, high], [low, high]], 0.2,
           classes=[mutable, None], observe=observe)
    assert bounds[:2] == pytest.approx([0.5, 0.6])


def test_restricted_temperature_requires_matching_held_out_labels() -> None:
    rung = Rung(constant("no-matching-labels", (0.5, 0.49, 0.01), 1.0))
    rung.calibrate([0, 0], torch.tensor([0, 0]))
    for action in (lambda: rung.temperature((1, 2)),
                   lambda: rung.risk(rung.observe_ranked(None), (1, 2)),
                   lambda: asked(rung.distribution, asked(rung.observe, None), (1, 2))):
        with pytest.raises(ValueError, match="without matching held-out labels"):
            action()
    assert (1, 2) not in rung.temperatures
    assert rung.risk(rung.observe_ranked(None), ((1, 2),)) == 0.0
    assert asked(rung.distribution, asked(rung.observe, None), ((1, 2),)).tolist() == [1.0]


def test_failed_recalibration_preserves_state_and_snapshots_labels() -> None:
    rung = Rung(constant("calibration-state", (0.6, 0.4), 1.0))
    labels = torch.tensor([0, 1], dtype=torch.int32)
    rung.calibrate([0, 1], labels)
    before = held(rung)
    labels[:] = 0
    assert rung.held_out is not None and rung.held_out[1].tolist() == [0, 1]
    for values, invalid in (([0, 1], torch.tensor([0, 2])),
                            ([0], torch.tensor([0, 1])),
                            ([0], torch.tensor([0.0])),
                            ([], torch.tensor([], dtype=torch.long))):
        with pytest.raises(ValueError, match="calibration"):
            rung.calibrate(values, invalid)
        assert held(rung) == before


def test_calibration_snapshots_labels_before_invoking_expert() -> None:
    labels = torch.tensor([0, 1])

    class MutatingExpert:
        manifest = Manifest("label-mutator", "1", Contract(("x",), "dist"))

        def invoke(self, value: Any) -> Any:
            labels[1] = 0
            return (0.6, 0.4)

    rung = Rung(MutatingExpert())
    rung.calibrate([0, 1], labels)
    assert labels.tolist() == [0, 0]
    assert rung.held_out is not None
    assert rung.held_out[1].tolist() == [0, 1]


def test_calibration_snapshots_value_sequence_before_invoking_expert() -> None:
    values = [0, 1]

    class MutatingExpert:
        manifest = Manifest("value-list-mutator", "1", Contract(("x",), "dist"))

        def invoke(self, value: Any) -> Any:
            values[1] = 0
            return (0.9, 0.1) if value == 0 else (0.1, 0.9)

    rung = Rung(MutatingExpert())
    rung.calibrate(values, torch.tensor([0, 1]))
    assert values == [0, 0]
    assert rung.held_out is not None
    assert tensor(rung.held_out[0]).exp().tolist()[1] == pytest.approx([0.1, 0.9])


@pytest.mark.parametrize("device", ["mps", "cuda"])
def test_accelerator_expert_can_fit_restricted_temperature(device: str) -> None:
    available = (torch.backends.mps.is_available() if device == "mps" else torch.cuda.is_available())
    if not available:
        pytest.skip(f"{device} is unavailable")

    class AcceleratorExpert:
        manifest = Manifest("accelerator-calibration", "1", Contract(("x",), "dist"))

        def invoke(self, value: Any) -> Any:
            return torch.tensor([0.6, 0.3, 0.1], device=device)

    rung = Rung(AcceleratorExpert())
    rung.calibrate([0, 1, 2, 3], torch.tensor([0, 1, 0, 1]))
    assert rung.held_out is not None
    observed = rung.observe_ranked(None)
    assert observed.top() == 0
    assert rung.temperature((0, 1)) > 0
    assert rung.risk(observed, (0, 1)) == pytest.approx(0.5, abs=0.03)


@pytest.mark.parametrize("output", [
    (1 + 2j, 1 + 0j),
    [np.complex128(1 + 2j), 1.0],
    np.array([1 + 2j, 1 + 0j]),
    np.array([np.complex128(1 + 2j), 1.0], dtype=object),
    np.array([torch.tensor(1 + 2j), 1.0], dtype=object),
    [torch.tensor(1 + 2j), torch.tensor(1 + 0j)],
    torch.tensor([1 + 2j, 1 + 0j]),
])
def test_observation_rejects_complex_weights(output: Any) -> None:
    rung = Rung(constant("complex-weights", output, 1.0))
    with pytest.raises(ValueError, match="real-valued"):
        asked(rung.observe, None)
    with pytest.raises(ValueError, match="real-valued"):
        rung.observe_ranked(None)


@pytest.mark.parametrize("output", [
    ("0.9", "0.1"),
    np.array(["0.9", "0.1"]),
    np.array(["0.9", 0.1], dtype=object),
    np.array([b"0.9", 0.1], dtype=object),
])
def test_observation_rejects_text_weights(output: Any) -> None:
    rung = Rung(constant("text-weights", output, 1.0))
    for observe in (rung.observe, rung.observe_ranked):
        with pytest.raises(ValueError, match="real-valued"):
            observe(None)


def test_observation_accepts_numeric_object_weights() -> None:
    values = np.array([Decimal("0.6"), Fraction(2, 5)], dtype=object)
    observation = Rung(constant("numeric-object-weights", values, 1.0)).observe_ranked(None)
    assert observation.weights == pytest.approx((0.6, 0.4))


def test_observation_rejects_masked_weights() -> None:
    masked = np.ma.array([0.99, 0.01], mask=[True, False])
    rung = Rung(constant("masked-weights", masked, 1.0))
    with pytest.raises(ValueError, match="masked weights"):
        rung.observe_ranked(None)
    unmasked = np.ma.array([0.99, 0.01], mask=[False, False])
    assert Rung(constant("unmasked-weights", unmasked, 1.0)).observe_ranked(None).top() == 0


@pytest.mark.parametrize("mode", ["default", "risk-certificate", "distribution-certificate"])
@pytest.mark.parametrize("ranked", [False, True])
def test_refinement_climbs_past_missing_restricted_calibration(mode: str, ranked: bool) -> None:
    low = Rung(constant("missing-calibration", (0.8, 0.15, 0.05), 1.0))
    high = Rung(constant("usable-calibration", (0.05, 0.9, 0.05), 2.0))
    low.calibrate([0, 1], torch.tensor([0, 0]))
    high.calibrate(list(range(10)), torch.tensor([1] * 9 + [2]))
    decision = (1, 2)

    def certificate(readings: Any, risk: Any, distribution: Any) -> Any:
        if mode == "distribution-certificate":
            distribution(0, decision)
        return {0: risk(0, decision)}

    callback = None if mode == "default" else certificate
    snapshots = []
    result = refine([0], [[low, high]], 0.2, classes=[decision],
                    certificate=callback, observe=snapshots.append, ranked=ranked)
    assert [s.available for s in snapshots] == [False, True]
    assert snapshots[0].abstained and math.isinf(snapshots[0].bound)
    assert not result.abstained and result.bound == pytest.approx(0.1, abs=0.02)
    assert result.cost == 3.0

    missing = refine([0], [[low]], float("inf"), classes=[decision], certificate=callback, ranked=ranked)
    assert missing.abstained and not missing.available and math.isinf(missing.bound)


def test_solve_many_preserves_unavailable_calibration_until_usable_rung() -> None:
    from nca.selective import solve_many

    class Consumer:
        manifest = Manifest("calibration-consumer", "1", Contract(("seq[dist]",), "out"))

        def certificate(self, readings: Any, risk: Any, distribution: Any) -> Any:
            distribution(0, (1, 2))
            return {0: risk(0, (1, 2))}

        def invoke(self, readings: Any) -> Any:
            return max((1, 2), key=readings[0].__getitem__)

    low = constant("missing-rung", (0.8, 0.15, 0.05), 1.0, Contract(("ch",), "dist"))
    high = constant("usable-rung", (0.05, 0.9, 0.05), 2.0, Contract(("ch",), "dist"))
    a, b = Rung(low), Rung(high)
    a.calibrate([0, 1], torch.tensor([0, 0]))
    b.calibrate(list(range(10)), torch.tensor([1] * 9 + [2]))
    route = plan_stable([Splitter(), low, high, Consumer()], ("text",), "out")
    assert route is not None
    answers = solve_many(route, {"dist": [a, b]}, "a", [float("inf"), 0.2])
    assert all(not answer.abstained and answer.cost == 3.0 for answer in answers)
    assert [answer.value for answer in answers] == [1, 1]


def test_unavailable_floor_does_not_stop_usable_account() -> None:
    low = Rung(constant("floor-missing", (0.8, 0.15, 0.05), 1.0))
    high = Rung(constant("floor-usable", (0.99, 0.009, 0.001), 2.0))
    low.calibrate([0, 1], torch.tensor([0, 0]))
    low.temperatures[None] = 1.0
    high.temperatures[None] = 1.0

    def floor(readings: Any, risk: Any, fixed: Any) -> Any:
        return risk(0, (1, 2))

    result = refine([0], [[low, high]], 0.02, floor=floor)
    assert not result.abstained and result.cost == 3.0
    assert result.bound == pytest.approx(0.01)


@pytest.mark.parametrize("ranked", [False, True])
def test_unavailable_fixed_item_can_become_irrelevant_after_another_climb(ranked: bool) -> None:
    unavailable = Rung(constant("fixed-unavailable", (0.8, 0.15, 0.05), 1.0))
    unavailable.calibrate([0, 1], torch.tensor([0, 0]))
    low = Rung(constant("switch-low", (0.5, 0.5), 1.0))
    high = Rung(constant("switch-high", (0.99, 0.01), 2.0))

    def certificate(readings: Any, risk: Any, distribution: Any) -> Any:
        if readings[1][0] < 0.9:
            return {0: risk(0, (1, 2)), 1: risk(1, None)}
        return {1: risk(1, None)}

    snapshots = []
    result = refine([0, 0], [[unavailable], [low, high]], 0.05,
                    certificate=certificate, observe=snapshots.append, ranked=ranked)
    assert [state.available for state in snapshots] == [False, True]
    assert snapshots[0].abstained and math.isinf(snapshots[0].bound)
    assert not result.abstained and result.bound == pytest.approx(0.01)
    assert result.cost == 4.0


@pytest.mark.parametrize("operation", ["risk", "distribution"])
def test_missing_calibration_is_reused_until_item_changes(operation: str) -> None:
    class CountingRung(Rung):
        missing_checks = 0

        def risk(self, log: Any, classes: Any=None, *, reading: Any=None) -> Any:
            self.missing_checks += classes == (1, 2)
            return super().risk(log, classes, reading=reading)

        def distribution(self, log: Any, classes: Any=None) -> Any:
            self.missing_checks += classes == (1, 2)
            return super().distribution(log, classes)

    missing = CountingRung(constant("missing-count", (0.8, 0.15, 0.05), 1.0))
    missing.calibrate([0, 1], torch.tensor([0, 0]))
    low = Rung(constant("many-low", (0.5, 0.5), 1.0))
    high = Rung(constant("many-high", (0.99, 0.01), 1.0))

    def certificate(readings: Any, risk: Any, distribution: Any) -> Any:
        if readings[1][0] < 0.9:
            if operation == "distribution":
                distribution(0, (1, 2))
            else:
                risk(0, (1, 2))
            raise AssertionError("missing calibration must make the account unavailable")
        return {1: risk(1, None)}

    result = refine([0, 0], [[missing], [low] * 8 + [high]], 0.05, certificate=certificate)
    assert not result.abstained and result.cost == 10.0
    assert missing.missing_checks == 1


@pytest.mark.parametrize("missing_operation", ["risk", "distribution"])
def test_missing_calibration_cache_is_scoped_to_query_type(missing_operation: str) -> None:
    from nca.ladder import MissingCalibrationError

    class PartialRung(Rung):
        def risk(self, log: Any, classes: Any=None, *, reading: Any=None) -> Any:
            if classes == (0, 1) and missing_operation == "risk":
                raise MissingCalibrationError("risk unavailable")
            return super().risk(log, classes, reading=reading)

        def distribution(self, log: Any, classes: Any=None) -> Any:
            if classes == (0, 1) and missing_operation == "distribution":
                raise MissingCalibrationError("distribution unavailable")
            return super().distribution(log, classes)

    partial = PartialRung(constant("partial-calibration", (0.7, 0.3), 1.0))
    low = Rung(constant("query-low", (0.5, 0.5), 1.0))
    high = Rung(constant("query-high", (0.99, 0.01), 1.0))

    def certificate(readings: Any, risk: Any, distribution: Any) -> Any:
        if readings[1][0] < 0.9:
            (risk if missing_operation == "risk" else distribution)(0, (0, 1))
        else:
            (distribution if missing_operation == "risk" else risk)(0, (0, 1))
        return {1: risk(1, None)}

    result = refine([0, 0], [[partial], [low, high]], 0.05, certificate=certificate)
    assert not result.abstained and result.bound == pytest.approx(0.01)
    assert result.cost == 3.0


def test_log_distribution_retains_underflowed_group_mass() -> None:
    rung = Rung(constant("log-groups", (1.0, 1.0, 1.0), 1.0))
    logits = torch.tensor([0.0, -1000.0, -1001.0], dtype=torch.float64)
    decision = ((0,), (1, 2))
    assert asked(rung.distribution, logits, decision).tolist() == [1.0, 0.0]
    logs = asked(rung.log_distribution, logits, decision)
    assert logs[0].item() == pytest.approx(0.0)
    assert logs[1].item() == pytest.approx(float(np.logaddexp(-1000.0, -1001.0)))


def test_log_distribution_keeps_gradients() -> None:
    rung = Rung(constant("log-gradient", (0.2, 0.3, 0.5), 1.0))
    logits = torch.tensor([-1.0, -3.0, -5.0], requires_grad=True)
    result = asked(rung.log_distribution, logits, ((0, 1), (2,)))
    result[1].backward()
    assert logits.grad is not None
    assert torch.isfinite(logits.grad).all()
    assert torch.count_nonzero(logits.grad) == 3


def test_log_distribution_respects_custom_probability_override() -> None:
    class CustomRung(Rung):
        def distribution(self, log: Any, classes: Any=None) -> Any:
            return torch.tensor([0.8, 0.2], dtype=torch.float64)

    rung = CustomRung(constant("custom-probabilities", (0.1, 0.9), 1.0))
    captured = []

    def certificate(readings: Any, risk: Any, distribution: Any) -> Any:
        captured.append((distribution(0, None), distribution.log(0, None)))
        return {0: 0.0}

    result = refine([0], [[rung]], 0.0, certificate=certificate)
    assert not result.abstained
    assert torch.allclose(captured[0][0], captured[0][1].exp())
    assert captured[0][0].tolist() == pytest.approx([0.8, 0.2])


def test_risk_allocation_preserves_smallest_positive_bound() -> None:
    smallest = math.nextafter(0.0, 1.0)
    shares = allocate_risk(smallest, [1.0, 2.0, 1.0])
    assert shares == [0.0, smallest, 0.0]


def test_log_groups_match_the_reference_across_extreme_rows() -> None:
    rng = np.random.default_rng(938)
    decision = ((7, 3), (0,), (4, 1, 6), (5, 2))
    rows = [torch.tensor(rng.uniform(-1500.0, 10.0, size=8), dtype=torch.float64) for _ in range(20)]
    rows.append(torch.tensor([0.0, -math.inf, -1000.0, -math.inf,
                              -2000.0, -1.0, -3.0, -math.inf], dtype=torch.float64))
    for row in rows:
        np.testing.assert_allclose(asked(Rung(None).log_distribution, row, decision).numpy(),
                                   asked(ladder_reference.Rung(None).log_distribution, row, decision).numpy(),
                                   rtol=1e-12, atol=1e-12)


@pytest.mark.parametrize("dtype", [torch.float32, torch.float64])
@pytest.mark.parametrize("seed", range(40))
def test_batched_risks_decide_by_the_reading_that_is_not_written_down(seed: int, dtype: torch.dtype) -> None:
    """Also where rounding makes shares of close weights the same, or leaves nothing of a decision's shares."""
    draw = np.random.default_rng(seed)
    width = int(draw.integers(1, 9))
    rung = Rung(None)
    rung.temperatures[None] = float(draw.choice([1e-3, 0.5, 1.0, 7.0, 1e9]))
    classes = draw.permutation(width)[:int(draw.integers(1, width + 1))].tolist()
    cuts = sorted(draw.choice(len(classes) + 1, 2).tolist())
    parts = [tuple(part) for part in (classes[:cuts[0]], classes[cuts[0]:cuts[1]], classes[cuts[1]:]) if part]
    decision = None if draw.random() < 0.3 else tuple(parts)
    if decision is not None:
        rung.temperatures[decision] = float(draw.choice([0.5, 1.0, 3.0]))
    rows = draw.normal(size=(64, width)) * float(draw.choice([1e-16, 1e-7, 1.0, 300.0, 1e5]))
    rows += draw.choice([0.0, 1.0, 40.0])
    rows[draw.random(rows.shape) < 0.1] = -math.inf
    rows[:, int(draw.integers(width)) if decision is None else classes[0]] = draw.choice([0.0, 1.0])
    logits = torch.tensor(rows, dtype=dtype)
    expected = asked(rung.risk_batch, logits, decision, reading=asked(rung.reading, logits))
    assert torch.equal(asked(rung.risk_batch, logits, decision), expected)
    for wrong in (math.nan, math.inf):
        spoilt = logits.clone()
        spoilt[-1, int(draw.integers(width))] = wrong
        with pytest.raises(ValueError, match="finite log weights"):
            asked(rung.risk_batch, spoilt, decision)


@pytest.mark.parametrize("place", ["certificate", "floor", "stop", "priority", "observe"])
def test_what_a_callback_of_a_climb_raises_comes_through(place: str) -> None:
    rungs = [Rung(constant(f"raising-{cost}", (0.4, 0.6), float(cost))) for cost in (1, 2)]

    def raises(*_: Any) -> Any:
        raise KeyError(place)

    with pytest.raises(KeyError, match=place):
        refine([0, 0], [rungs, rungs], 0.1, **{place: raises})
