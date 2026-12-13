"""An acquirer testing its candidates in Elisa decides as one testing them through Python (§20.9, §20.22)."""

import os
import random
from collections.abc import Hashable, Sequence
from pathlib import Path

import pytest
from test_native_replay import KINDS, libraries

from nca.abi import Contract, Manifest, Module
from nca.retention.acquisition import CertifiedAcquirer, Ranked
from nca.retention.testing import Examiner, FreshCases

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
__all__ = ["libraries"]
CONTRACT = Contract(("hypothetical-input",), "hypothetical-output")


class Twin:
    """A Python twin of a native test library: ``expert`` echoes the first byte, ``hesitant`` inverts it and
    abstains when the second byte is zero."""

    def __init__(self, kind: str) -> None:
        self.manifest = Manifest(kind, "1", CONTRACT, effects=frozenset())

    def invoke(self, key: bytes) -> bytes | None:
        if self.manifest.module_id.startswith("expert"):
            return key[:1]
        return None if key[1] == 0 else bytes([key[0] ^ 255])


class Native:
    """The native forms of the twins, and one stream for the contract."""

    def __init__(self, libraries: dict[str, Path], stream: FreshCases) -> None:
        self._examiners = {kind: Examiner(libraries[kind], capacity=3) for kind in KINDS}
        self._stream = stream

    def examiner(self, module: Module, contract: Contract) -> Examiner | None:
        return self._examiners[module.manifest.module_id.split("@")[0]]

    def stream(self, contract: Contract) -> FreshCases | None:
        return self._stream


@pytest.mark.parametrize("seed", range(20))
def test_native_tests_admit_as_the_python_tests_do(libraries: dict[str, Path], seed: int) -> None:
    generator = random.Random(seed)
    accuracy = generator.choice([1.0, 1.0, 0.995, 0.9])
    cases = []
    for _ in range(generator.choice([60, 400, 3000])):
        input = bytes([generator.randrange(256), generator.choice([0, 255])])
        cases.append((input, input[:1] if generator.random() < accuracy else bytes([input[0] ^ 1])))
    order = generator.sample(KINDS, len(KINDS))
    seen: list[list[Hashable]] = []

    def fit(contract: Contract, keys: Sequence[Hashable], labels: Sequence[Hashable]) -> Ranked:
        seen.append(list(zip(keys, labels, strict=True)))
        return Ranked(tuple((lambda kind=kind: Twin(kind)) for kind in order))

    terms = dict(train=16, stages=(4, 16), tolerance=0.2, confidence=0.05,
                 batch_limit=generator.choice([None, 3]), validation_cases=generator.choice([None, 64]))
    outcomes = []
    for native in (False, True):
        stream = FreshCases(cases)
        seen.clear()
        acquire = CertifiedAcquirer(fit, lambda contract, count: stream.take(count) or None, **terms,
                                    native=Native(libraries, stream) if native else None)
        admitted = acquire(CONTRACT)
        outcomes.append((None if admitted is None else admitted.manifest.module_id, acquire.labels,
                         stream.position, [list(examples) for examples in seen],
                         None if admitted is None else acquire.rate(admitted)))
    assert outcomes[0] == outcomes[1]
    assert outcomes[0][1] == outcomes[0][2]
