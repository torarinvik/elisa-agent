"""Vector bridges preserve nominal interfaces and generalize coordinate mixing."""

from array import array
from collections.abc import Iterator
from itertools import chain
from pathlib import Path

import pytest

from nca import native
from nca.abi import Contract
from nca.objects import Store
from nca.packages import install
from nca.learning.vector import AffineFitting, VectorAffineAdapter, fit_vector_affine, vector_affine_object

# Least squares are fitted only by the native episodes kernel.
pytestmark = pytest.mark.skipif(native.load("episodes") is None, reason="needs the native episodes kernel")


@pytest.mark.parametrize("inputs,outputs", [(0, 0), (0, 1), (1, 1), (2, 3), (4, 2), (2, 0)])
def test_dimensions_and_artifact_round_trip(tmp_path: Path, inputs: int, outputs: int) -> None:
    xs = [tuple(0.0 for _ in range(inputs))]
    xs += [tuple(float(i == j) for j in range(inputs)) for i in range(inputs)]

    def target(x: tuple[float, ...]) -> tuple[float, ...]:
        return tuple(sum((i + j + 1) * v for i, v in enumerate(x)) + j + 0.25
                     for j in range(outputs))

    model = fit_vector_affine(Contract(("source",), "target"), xs, list(map(target, xs)), cost=1)
    fresh = tuple(0.37 * (i + 1) for i in range(inputs))
    assert model.invoke(fresh) == pytest.approx(target(fresh))
    store = Store()
    obj = vector_affine_object(model, size=64)
    ref = store.put(obj)
    store.save(tmp_path)
    restored = install(Store.open(tmp_path), ref)[0]
    assert restored.invoke(fresh) == model.invoke(fresh)
    assert not obj.dependencies
    assert restored.manifest.contract == Contract(("source",), "target")
    with pytest.raises(ValueError, match="dimension"):
        model.invoke(fresh + (1.0,))


def test_invalid_data_and_rank_deficiency() -> None:
    contract = Contract(("source",), "target")
    for xs, ys in [([], []), ([(0.0,)], []), ([(0.0,), (1.0, 2.0)], [(0.0,), (1.0,)]),
                   ([(0.0,)], [(float("inf"),)]), ([[0.0]], [(1.0,)]),
                   ([(1,)], [(1.0,)])]:
        with pytest.raises(ValueError):
            fit_vector_affine(contract, xs, ys, cost=1)
    model = fit_vector_affine(contract, [(2.0,), (2.0,)], [(1.0,), (3.0,)], cost=1)
    assert model.invoke((2.0,)) == pytest.approx((2.0,))


def test_bulk_tuple_fit_preserves_the_observation_contract(monkeypatch: pytest.MonkeyPatch) -> None:
    kernel = native.load("episodes")
    pack = getattr(kernel, "pack_affine_examples", None)
    if pack is None:
        pytest.skip("needs the bulk affine row encoder")
    packed: list[bool] = []

    def record(*args: object) -> bool:
        result = bool(pack(*args))
        packed.append(result)
        return result

    class Reversed(tuple[float, ...]):
        def __iter__(self) -> Iterator[float]:
            return reversed(self[:])

    class FloatSubclass(float):
        def __float__(self) -> float:
            pytest.fail("an observation must be an exact float")

    monkeypatch.setattr(kernel, "pack_affine_examples", record)
    contract = Contract(("source",), "target")
    labels = [(1.0,), (3.0,), (4.0,)]
    keys = [(0.0, 0.0), (1.0, 0.0), (0.0, 1.0)]
    exact = fit_vector_affine(contract, keys, labels, cost=1)
    custom = fit_vector_affine(contract, [keys[0], Reversed((0.0, 1.0)), keys[2]], labels, cost=1)
    assert exact.rows() == custom.rows()
    assert exact.invoke((1.0, 1.0)) == pytest.approx((6.0,))
    with pytest.raises(ValueError, match="finite floats"):
        fit_vector_affine(contract, keys, [labels[0], (FloatSubclass(3.0),), labels[2]], cost=1)
    assert packed == [True, False, False]


def test_typed_bridge_uses_teacher_only_during_training() -> None:
    from nca.abi import Manifest
    from nca.learning.interfaces import propose_adapter

    class Source:
        manifest = Manifest("source", "1", Contract(("input",), "source"), effects=frozenset())

        def invoke(self, x: tuple[float, ...]) -> tuple[float, ...]:
            return x

    class Teacher:
        manifest = Manifest("teacher", "1", Contract(("input",), "target"), effects=frozenset())
        calls = 0

        def invoke(self, x: tuple[float, ...]) -> tuple[float, ...]:
            self.calls += 1
            return (x[0] + 2 * x[1], x[0] - x[1], 0.5 + x[1])

    class Consumer:
        manifest = Manifest("head", "1", Contract(("target",), "output"), effects=frozenset())

        def invoke(self, x: tuple[float, ...]) -> bool:
            return x[0] + x[2] > x[1]

    class Baseline:
        manifest = Manifest("baseline", "1", Contract(("input",), "output"))

        def invoke(self, x: tuple[float, ...]) -> bool:
            return True

    teacher = Teacher()
    proposal = propose_adapter(Baseline(), Source(), teacher, Consumer(),
                               [((0.0, 0.0),), ((1.0, 0.0),), ((0.0, 1.0),)],
                               decoder_cost=1, fit=fit_vector_affine)
    assert proposal.expert.invoke((0.3, 0.7)) is True
    assert proposal.expert.invoke((0.3, -0.7)) is False
    assert teacher.calls == 3


def test_packed_fitting_and_batches_agree_with_tuples() -> None:
    contract = Contract(("source",), "target")
    keys = [(float(i), float(i * i % 7), 1.5 - i) for i in range(12)]
    labels = [(2.0 * a - b + 0.5, a + c) for a, b, c in keys]
    model = fit_vector_affine(contract, keys, labels, cost=1)
    fitting = AffineFitting(len(keys), 3, 2)
    packed = fitting.fit(contract, array("d", chain.from_iterable(keys)), array("d", chain.from_iterable(labels)),
                         cost=1)
    again = fitting.fit(contract, array("d", chain.from_iterable(keys)), array("d", chain.from_iterable(labels)),
                        cost=1)
    assert packed.rows() == model.rows() == again.rows() and packed.manifest == model.manifest
    outputs = array("d", bytes(8 * 2 * len(keys)))
    packed.invoke_into(array("d", chain.from_iterable(keys)), outputs, len(keys))
    assert list(outputs) == [value for key in keys for value in model.invoke(key)]
    assert list(outputs) == pytest.approx([value for label in labels for value in label])
    with pytest.raises(ValueError, match="shape"):
        fitting.fit(contract, array("d", [0.0] * 3), array("d", [0.0] * 2), cost=1)


def test_nonfinite_examples_and_predictions_are_refused() -> None:
    contract = Contract(("source",), "target")
    fitting = AffineFitting(2, 1, 1)
    with pytest.raises(ValueError, match="finite"):
        fitting.fit(contract, array("d", [0.0, float("nan")]), array("d", [1.0, 2.0]), cost=1)
    huge = VectorAffineAdapter(contract, [(1e308,), (0.0,)], cost=1)
    with pytest.raises(ValueError, match="finite"):
        huge.invoke((10.0,))
    with pytest.raises(ValueError, match="finite"):
        huge.invoke_into(array("d", [float("inf")]), array("d", [0.0]), 1)
    with pytest.raises(ValueError, match="fit the interface"):
        huge.invoke_into(array("d", [1.0, 2.0]), array("d", [0.0]), 1)
