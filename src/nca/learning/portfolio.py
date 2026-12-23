"""Choose among supplied learners on training examples alone.

Each learner fits a training part and is scored on a separate selection part of
the same examples. Calling a portfolio refits the best on all of them, giving one
frozen candidate for a caller's fresh-case gate; ``ranked`` offers every learner
with training support, best first. Selection reads no fresh case, so it spends no
gate confidence, and its score is not evidence of correctness.
"""

from array import array
from collections.abc import Callable, Hashable, Sequence
from dataclasses import dataclass, field
from typing import Any

from nca import native
from nca.abi import Contract, Module
from nca.effects import invoke_scoped
from nca.learning.references import subjects as reference
from nca.retention.acquisition import Ranked
from nca.runtime import UnresolvedRequest

Learner = Callable[[Contract, Sequence[Hashable], Sequence[Hashable]], Module | None]
FAILURES = (UnresolvedRequest, ValueError, TypeError, ArithmeticError, IndexError, KeyError,
            AttributeError, RecursionError)


_EVERY = 5
"""One example in this many is kept from the learners, to score them on."""


@dataclass
class Portfolio:
    """A fitter over named learners; every fifth example forms the selection part.

    A learner that refuses or raises a declared failure is skipped; a refusal
    on a selection case scores zero for that case. Resource exhaustion
    propagates. Earlier learners win ties. ``last`` records selection scores,
    ``tried`` the learners refitted in order and ``chosen`` the latest of them.
    """

    learners: Sequence[tuple[str, Learner]]
    agree: Callable[[Any, Any], bool] = lambda left, right: bool(left == right)
    last: dict[str, int] = field(default_factory=dict)
    chosen: str | None = None
    tried: list[str] = field(default_factory=list)

    def __post_init__(self) -> None:
        if not self.learners or len({name for name, _ in self.learners}) != len(self.learners):
            raise ValueError("learners need distinct names")

    def __call__(self, contract: Contract, keys: Sequence[Hashable], labels: Sequence[Hashable]) -> Module | None:
        builders = self.ranked(contract, keys, labels).builders
        return builders[0]() if builders else None

    def ranked(self, contract: Contract, keys: Sequence[Hashable], labels: Sequence[Hashable]) -> Ranked:
        """Every learner scoring above zero, best first; each refits only when built."""
        if len(keys) != len(labels):
            raise ValueError("keys and labels must correspond")
        self.last, self.chosen, self.tried = {}, None, []
        fit_keys, fit_labels = list(keys), list(labels)
        del fit_keys[::_EVERY], fit_labels[::_EVERY]
        modules: list[Module | None] = [None] * len(self.learners)

        def answer(learner: int, case: int) -> int:
            """Whether a learner made a module, or with a case whether that module is right on it."""
            try:
                if case < 0:
                    modules[learner] = self.learners[learner][1](contract, fit_keys, fit_labels)
                    return modules[learner] is not None
                module, key = modules[learner], keys[case]
                assert module is not None
                value = invoke_scoped(module, key) if len(contract.inputs) == 1 else invoke_scoped(module, *key)
                return bool(self.agree(value, labels[case]))
            except FAILURES:
                return 0
        scores = array("q", [-1] * len(self.learners))
        kernel: Any = native.load("searches") or reference
        try:
            order = kernel.rank_learners(len(self.learners), len(keys), _EVERY, scores, answer)
        finally:
            self.last = {name: score for (name, _), score in zip(self.learners, scores, strict=True) if score >= 0}

        def builder(name: str) -> Callable[[], Module | None]:
            def build() -> Module | None:
                self.chosen = name
                self.tried.append(name)
                try:
                    return dict(self.learners)[name](contract, keys, labels)
                except FAILURES:
                    return None
            return build
        return Ranked(tuple(builder(self.learners[learner][0]) for learner in order))
