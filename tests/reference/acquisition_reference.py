"""Certified acquisition in plain Python, for comparison with the native decisions (§20.9, §20.16, §20.18, §45.6)."""

from __future__ import annotations

from collections.abc import Callable, Hashable, Sequence
from fractions import Fraction
from typing import Any

from retention_reference import _disjoint_pairs

from nca.abi import Contract, Module
from nca.effects import invoke_scoped
from nca.native import required
from nca.retention.acquisition import Fitter, Ranked, Sampler, _equal
from nca.retention.certification import loss_test, validation_plan
from nca.retention.sampled import decision_level
from nca.retention.screening import ScreenResult, _binary64
from nca.stats import family_audit_alpha


class ScreenReference:
    def __init__(self, *, cases: int, confidence: float, key: Callable[[Any], Hashable],
                 separates: Callable[[Any, Any], bool]) -> None:
        self.cases, self.confidence = cases, Fraction(confidence)
        self.key, self.separates = key, separates
        self.decisions = self.rejections = 0
        self.last: ScreenResult | None = None

    def reject(self, cases: Sequence[tuple[Any, Any]], tolerance: float, *,
               index: int | None = None) -> bool:
        n = len(cases)
        if not 2 <= n <= self.cases or not 0 < tolerance < 1:
            raise ValueError("invalid screen size or tolerance")
        index = self.decisions if index is None else index
        if isinstance(index, bool) or not isinstance(index, int) or index < self.decisions:
            raise ValueError("screen decision indices must increase without reuse")
        level = self.confidence / ((index + 1) * (index + 2))
        self.decisions = index + 1
        needed = required("retaining").contradictions_needed(n, _binary64(Fraction(tolerance), 1.0), _binary64(self.confidence, 0.0),
                                               index)
        threshold = None if needed < 0 else needed
        keys = [self.key(value) for value, _ in cases]
        pairs = _disjoint_pairs(cases, keys, self.separates)
        # Runtime certificate check: endpoints are distinct and each pair
        # really witnesses an incompatible target for an identical input.
        used: set[int] = set()
        for a, b in pairs:
            if a in used or b in used or a == b or keys[a] != keys[b] \
                    or not self.separates(cases[a][1], cases[b][1]):
                raise ValueError("invalid contradiction certificate")
            used.update((a, b))
        self.last = ScreenResult(n, tuple(pairs), threshold, level)
        self.rejections += self.last.rejected
        return self.last.rejected


def _invoke(module: Module, contract: Contract, key: Any) -> Any:
    return invoke_scoped(module, key) if len(contract.inputs) == 1 else invoke_scoped(module, *key)


class CertifiedAcquirerReference:
    def __init__(self, fit: Fitter, sample: Sampler, *, train: int, tolerance: float,
                 confidence: float, agree: Callable[[Any, Any], bool] = _equal,
                 screen: ScreenReference | None = None,
                 stages: Sequence[int] | None = None,
                 batch_limit: int | None = None, validation_cases: int | None = None,
                 known_decisions: int | None = None) -> None:
        schedule = (train,) if stages is None else tuple(stages)
        self.fit, self.sample, self.train, self.agree = fit, sample, train, agree
        self.tolerance, self.confidence = tolerance, confidence
        self.screen = screen
        self.stages = schedule
        self.batch_limit = batch_limit
        self.validation_cases = validation_cases
        self.known_decisions = known_decisions
        self.decisions = 0
        self.labels = 0
        self.certified: dict[str, float] = {}

    def __call__(self, contract: Contract) -> Module | None:
        index = self.decisions
        if self.known_decisions is None:
            level = decision_level(self.confidence, index)
        elif index >= self.known_decisions:
            return None
        else:
            level = family_audit_alpha(self.confidence, self.known_decisions)
        self.decisions += 1
        level = level if len(self.stages) == 1 else family_audit_alpha(level, len(self.stages))
        whole = validation_plan(self.tolerance, level, self.validation_cases)
        if whole[1] < 0:
            return None
        training: list[tuple[Any, Any]] = []
        prefix = min(self.screen.cases, self.stages[0]) if self.screen is not None else 0
        if prefix >= 2:
            drawn = self.sample(contract, prefix)
            if drawn is not None:
                self.labels += len(drawn)
                training.extend(drawn)
            if len(training) != prefix:
                return None
            if self.screen is not None and self.screen.reject(training, self.tolerance):
                return None
        for stage, size in enumerate(self.stages):
            remaining = size - len(training)
            if remaining > 0:
                drawn = self.sample(contract, remaining)
                if drawn is not None:
                    self.labels += len(drawn)
                    training.extend(drawn)
                if drawn is None or len(drawn) != remaining:
                    return None
            examples = training if len(training) == size else training[:size]
            fitted = self.fit(contract, [k for k, _ in examples], [v for _, v in examples])
            if fitted is None:
                continue
            count = len(fitted.builders) if isinstance(fitted, Ranked) else 1
            if not count:
                continue
            share = level if count == 1 else family_audit_alpha(level, count)
            cases, allowance = whole if share == level else validation_plan(
                self.tolerance, share, self.validation_cases)
            if allowance < 0:
                return None
            for rank in range(count):
                module = fitted.builders[rank]() if isinstance(fitted, Ranked) else fitted
                if module is None:
                    continue
                if module.manifest.contract != contract:
                    raise ValueError("the fitted expert does not have the requested contract")
                retain = self.train - len(training) if stage + 1 < len(self.stages) else 0
                admitted, observed = self._test(module, contract, cases, allowance, retain)
                if admitted is None:
                    return None
                if admitted:
                    self.certified[module.manifest.module_id] = self.tolerance
                    return module
                training.extend(observed)
        return None

    def _test(self, module: Module, contract: Contract, cases: int, allowance: int,
              retain: int) -> tuple[bool | None, Sequence[tuple[Any, Any]]]:
        """Freeze this candidate for one fresh test. Retain bounded drawn
        examples for fitting a later candidate only after this test returns."""
        def draw(count: int) -> Sequence[tuple[Any, Any]] | None:
            held = self.sample(contract, count)
            if held is not None:
                self.labels += len(held)
            return held

        result = loss_test(draw, lambda case: self.agree(
            _invoke(module, contract, case[0]), case[1]),
            cases=cases, max_errors=allowance, retain=retain,
            batch_limit=self.batch_limit)
        return result.passed, result.retained
