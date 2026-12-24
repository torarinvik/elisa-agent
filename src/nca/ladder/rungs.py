"""Experts read through temperatures that Elisa fits to held-out observations and keeps (``native/ladder``)."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping, MutableMapping, Sequence
from dataclasses import replace
import math
from typing import Any

import numpy as np
import torch

from nca import ladder as _ladder
from nca.abi import Module
from nca.effects import invoke_scoped
from nca.held import Held
from nca.ladder import Decision, DecisionKey, RankedObservation, _ask, _flat, _packed, decision_key

# What reads rows and decides by that reading in one call, for the types that keep the reading's own numbers.
_READ_ALONG = {torch.float64: "rung_own_risks", torch.float32: "rung_own_risks_f32"}


class _Temperatures(MutableMapping[DecisionKey, float]):
    """The temperatures a rung knows, by decision."""

    def __init__(self, kept: Any) -> None:
        self._kept = kept

    def __getitem__(self, key: DecisionKey) -> float:
        found = _ask("known_temperature", self._kept, *_packed(key))
        if not len(found):
            raise KeyError(key)
        return float(found[0])

    def __setitem__(self, key: DecisionKey, temperature: float) -> None:
        _ask("state_temperature", self._kept, *_packed(key), temperature)

    def __delitem__(self, key: DecisionKey) -> None:
        raise TypeError("a rung forgets its temperatures only when it is calibrated again")

    def __iter__(self) -> Iterator[DecisionKey]:
        """The decisions in the order of their classes, the whole output first, an entry of one class as that class."""
        known = _ask("rung_temperatures", self._kept)
        sizes, classes = iter(known["sizes"]), iter(known["classes"])
        for entries in known["entries"]:
            yield tuple(next(classes) if size == 1 else tuple(next(classes) for _ in range(size))
                        for size in [next(sizes) for _ in range(entries)]) if entries else None

    def __len__(self) -> int:
        return len(_ask("rung_temperatures", self._kept)["entries"])


class _Shares(torch.autograd.Function):
    """A rung's shares for log weights that keep track of gradients."""

    @staticmethod
    def forward(ctx: Any, log: torch.Tensor, rung: Rung, key: DecisionKey, logarithmic: bool) -> torch.Tensor:
        ctx.save_for_backward(log)
        ctx.terms = key, rung.temperature(key), logarithmic
        return rung._shares(log.detach(), key, logarithmic)

    @staticmethod
    def backward(ctx: Any, *wanted: Any) -> Any:
        (log,), (key, temperature, logarithmic) = ctx.saved_tensors, ctx.terms
        output = np.empty(log.numel())
        _ask("shares_back", _flat(log, torch.float64), log.shape[-1], *_packed(key), temperature,
             _flat(wanted[0], torch.float64), logarithmic, output)
        return torch.from_numpy(output.reshape(log.shape)).to(log), None, None, None


class _Risks(torch.autograd.Function):
    """A rung's risks for log weights that keep track of gradients."""

    @staticmethod
    def forward(ctx: Any, log: torch.Tensor, rung: Rung, key: DecisionKey, choosers: np.ndarray) -> torch.Tensor:
        ctx.save_for_backward(log)
        ctx.terms = key, rung.temperature(key), choosers
        return rung._risks(log.detach(), key, choosers)

    @staticmethod
    def backward(ctx: Any, *wanted: Any) -> Any:
        (log,), (key, temperature, choosers) = ctx.saved_tensors, ctx.terms
        output = np.empty(log.numel())
        _ask("risks_back", _flat(log, torch.float64), choosers, log.shape[-1], *_packed(key), temperature,
             _flat(wanted[0], torch.float64), output)
        return torch.from_numpy(output.reshape(log.shape)).to(log), None, None, None


def _weights(output: Any) -> np.ndarray:
    """An expert's output as a vector of binary64 weights."""
    if isinstance(output, np.ma.MaskedArray) and np.ma.is_masked(output):
        raise ValueError("expert output must not contain masked weights")
    weights = None
    if isinstance(output, (tuple, list, np.ndarray)):
        try:
            raw = np.asarray(output)
        except (TypeError, ValueError, RuntimeError):
            raw = None
        if raw is not None:
            if raw.dtype.kind not in "biufO" or (raw.dtype.kind == "O" and any(
                    isinstance(x, (str, bytes, complex, np.complexfloating)) or
                    (isinstance(x, torch.Tensor) and x.is_complex()) for x in raw.flat)):
                raise ValueError("expert output must contain real-valued weights")
            try:
                weights = np.asarray(raw, dtype=np.float64)
            except (TypeError, ValueError, RuntimeError):
                pass  # Some valid tensor-containing sequences require PyTorch conversion.
    if weights is None:
        given = output if isinstance(output, torch.Tensor) else torch.tensor(output)
        if given.is_complex():
            raise ValueError("expert output must contain real-valued weights")
        weights = given.detach().cpu().to(torch.float64).numpy()
    if weights.ndim != 1:
        raise ValueError("expert output must be a one-dimensional weight vector")
    return np.ascontiguousarray(weights)


def all_weights(module: Module, values: Sequence[Any]) -> list[np.ndarray]:
    """What an expert gives for each value, asked in their order, as vectors of binary64 weights."""
    return [_weights(invoke_scoped(module, value)) for value in values]


class Rung(Held, decided=("temperature",)):
    """An expert read through temperatures fitted on held-out labeled inputs:
    one for its full output and one for each restricted decision it serves."""

    def __init__(self, module: Module, temperatures: Mapping[DecisionKey, float] | None = None,
                 held_out: tuple[torch.Tensor, torch.Tensor] | None = None) -> None:
        self.module = module
        self._kept = _ask("open_rung")
        if held_out is not None:
            self.held_out = held_out
        if temperatures:
            self.temperatures.update(temperatures)

    @classmethod
    def _keeping(cls, module: Module, kept: Any) -> Rung:
        """A rung for ``module`` with temperatures and observations that Elisa made."""
        rung = cls(module)
        rung._kept = kept
        return rung

    @property
    def temperatures(self) -> MutableMapping[DecisionKey, float]:
        return _Temperatures(self._kept)

    @temperatures.setter
    def temperatures(self, temperatures: Mapping[DecisionKey, float]) -> None:
        self._kept = _ask("forgetting_rung", self._kept)
        self.temperatures.update(temperatures)

    @property
    def held_out(self) -> tuple[torch.Tensor, torch.Tensor] | None:
        """The observations and labels that decisions are fitted to, as copies."""
        known = _ask("rung_observations", self._kept)
        if not len(known["labels"]):
            return None
        return (torch.tensor(known["logs"], dtype=torch.float64).reshape(-1, known["width"]),
                torch.tensor(known["labels"], dtype=torch.int64))

    @held_out.setter
    def held_out(self, held_out: tuple[torch.Tensor, torch.Tensor] | None) -> None:
        logs, labels = held_out if held_out is not None else (torch.empty((0, 0)), torch.empty(0))
        self._kept = _ask("observing_rung", self._kept, _flat(logs, torch.float64), logs.shape[1],
                          _flat(labels, torch.int64))

    def __getstate__(self) -> dict[str, Any]:
        return {**{name: value for name, value in vars(self).items() if name != "_kept"},
                "temperatures": dict(self.temperatures), "held_out": self.held_out}

    def __setstate__(self, state: Mapping[str, Any]) -> None:
        self._kept = _ask("open_rung")
        for name, value in state.items():
            # Rungs that were saved earlier also have two caches of this kind.
            if not name.startswith("_missing_"):
                setattr(self, name, value)

    @property
    def cost(self) -> float:
        return self.module.manifest.cost

    def observe(self, value: Any) -> torch.Tensor:
        """Binary64 log-probabilities with a smallest-positive numerical floor."""
        return self.observe_ranked(value).logits

    def observe_ranked(self, value: Any) -> RankedObservation:
        """Observe once while retaining exact binary64 weight ordering."""
        weights = _weights(invoke_scoped(self.module, value))
        logs = np.empty_like(weights)
        _ask("observed_logs", weights, logs)
        return RankedObservation(torch.from_numpy(logs), tuple(weights.tolist()))

    def calibrate(self, values: Sequence[Any], labels: torch.Tensor) -> None:
        """Replace held-out observations and temperature only after fitting succeeds."""
        if (not isinstance(labels, torch.Tensor) or labels.ndim != 1 or labels.is_quantized
                or labels.is_floating_point() or labels.is_complex() or labels.dtype == torch.bool
                or len(values) == 0 or labels.numel() != len(values)):
            raise ValueError("calibration needs nonempty values and one integer label per value")
        targets = _flat(labels, torch.int64).copy()
        observations = torch.stack([self.observe(value) for value in tuple(values)])
        self._kept = _ask("fit_rung", _flat(observations, torch.float64), observations.shape[1], targets)

    def temperature(self, classes: Decision = None) -> float:
        """Temperature of the decision over ``classes``, fitted on first use on
        the held-out inputs whose label is among them, by the likelihood of
        the label's entry."""
        found: float = _ask("rung_temperature", self._kept, *_packed(decision_key(classes)))
        return found

    def _shares(self, log: torch.Tensor, key: DecisionKey, logarithmic: bool) -> torch.Tensor:
        if log.requires_grad and torch.is_grad_enabled():
            tracked: torch.Tensor = _Shares.apply(log, self, key, logarithmic)
            return tracked
        classes, sizes = _packed(key)
        width, narrow = log.shape[-1], log.dtype == torch.float32
        shape = (*log.shape[:-1], len(sizes) or width)
        output = np.empty(math.prod(shape), dtype=np.float32 if narrow and not logarithmic else np.float64)
        if narrow:
            _ask("rung_log_shares_f32" if logarithmic else "rung_shares_f32", self._kept, _flat(log, torch.float32),
                 width, classes, sizes, output)
        else:
            _ask("rung_shares", self._kept, _ladder._logs(log, key), width, classes, sizes, logarithmic, output)
        shares = torch.from_numpy(output.reshape(shape))
        if logarithmic:
            return shares if log.device.type in ("cpu", "mps") else shares.to(log.device)
        return shares.to(log.device, log.dtype if log.is_floating_point() else torch.get_default_dtype())

    def _risks(self, log: torch.Tensor, key: DecisionKey, choosers: np.ndarray) -> torch.Tensor:
        if log.requires_grad and torch.is_grad_enabled():
            tracked: torch.Tensor = _Risks.apply(log, self, key, choosers)
            return tracked
        output = np.empty(log.shape[:-1])
        _ask("rung_risks", self._kept, _ladder._logs(log, key), choosers, log.shape[-1], *_packed(key),
             output.reshape(-1))
        return torch.from_numpy(output)

    def _own_risks(self, log: torch.Tensor, key: DecisionKey) -> torch.Tensor:
        """The risks where the rows' own reading decides."""
        output = np.empty(log.shape[:-1])
        _ask(_READ_ALONG[log.dtype], self._kept, _flat(log, log.dtype), log.shape[-1], *_packed(key), output.reshape(-1))
        return torch.from_numpy(output)

    def _reads_plainly(self) -> bool:
        """Whether the kernel may read along with the risk, since nobody replaced ``reading``."""
        return type(self).reading is Rung.reading and "reading" not in vars(self)

    def reading(self, log: torch.Tensor | RankedObservation) -> torch.Tensor:
        """Numerical probabilities; ranked ordering remains on the observation."""
        return self._entries(log, None, logarithmic=False)

    def read(self, value: Any, classes: Decision, ranked: bool
             ) -> tuple[RankedObservation, torch.Tensor, float | None]:
        """Observe a value once: what was seen, its reading, and the risk of a decision, or None where no held-out label
        tells how to calibrate it. ``ranked`` decides by the original weights, and otherwise the reading decides."""
        weights = _weights(invoke_scoped(self.module, value))
        logs, reading = np.empty_like(weights), np.empty_like(weights)
        risk = _ask("rung_read", self._kept, weights, *_packed(decision_key(classes)), ranked, logs, reading)
        return (RankedObservation(torch.from_numpy(logs), tuple(weights.tolist())), torch.from_numpy(reading),
                None if risk < 0 else risk)

    def risk(self, log: torch.Tensor | RankedObservation, classes: Decision = None, *,
             reading: torch.Tensor | None = None) -> float:
        """Calibrated error probability for one observation over ``classes``.

        A ranked observation chooses the winning class by its original weights;
        a tensor chooses from its numerical reading. Consumers must use the
        same choice: the numerical reading can contain ties. The optional
        ``reading`` reuses the numerical reading of this observation; callers
        must supply the reading for this observation and calibration.
        """
        key = decision_key(classes)
        if isinstance(log, RankedObservation):
            log, choosers = log.logits, np.asarray(log.weights, dtype=np.float64)
        elif reading is None and log.ndim == 1 and log.dtype in _READ_ALONG and self._reads_plainly():
            return float(self._own_risks(log.detach()[None], key)[0])
        else:
            weights = self.reading(log) if reading is None else reading
            if log.ndim != 1:
                raise ValueError("decision risk requires a one-dimensional logit vector")
            if not isinstance(weights, torch.Tensor) or weights.shape != log.shape:
                raise ValueError("reused reading must match the observation's shape")
            _ladder._check_real(log, "log weights")
            _ladder._check_real(weights, "reused reading")
            choosers = _ladder._choosers(weights, key)
        found: float = _ask("rung_risk", self._kept, _ladder._logs(log, key), choosers, *_packed(key))
        return found

    def risk_batch(self, log: torch.Tensor, classes: Decision = None, *,
                   reading: torch.Tensor | None = None,
                   ordering: torch.Tensor | None = None) -> torch.Tensor:
        """Calibrated decision risks for logits with leading batch dimensions.

        Selection follows the numerical reading unless original ordering weights
        are supplied. A supplied reading must belong to the same observation and
        calibration; ordering weights must belong to the same observation and
        be floating-point values used by the consumer for its selection. Supply
        at most one of them. The binary64 risks are on the CPU.
        """
        if not isinstance(log, torch.Tensor) or log.ndim < 2 or log.shape[-1] == 0:
            raise ValueError("batched risk requires logits with a nonempty final dimension")
        if reading is not None and ordering is not None:
            raise ValueError("supply either a reused reading or ordering weights")
        supplied = ordering if ordering is not None else reading
        if supplied is not None and (not isinstance(supplied, torch.Tensor) or supplied.shape != log.shape):
            raise ValueError("reused reading or ordering must match the observation's shape")
        if ordering is not None and not ordering.is_floating_point():
            raise ValueError("ordering weights must use a floating-point dtype")
        _ladder._check_real(log, "log weights")
        key = decision_key(classes)
        if supplied is None:
            if log.dtype in _READ_ALONG and not (log.requires_grad and torch.is_grad_enabled()) and self._reads_plainly():
                return self._own_risks(log, key)
            supplied = self.reading(log.detach())
        _ladder._check_real(supplied, "reused reading or ordering")
        return self._risks(log, key, _ladder._choosers(supplied, key))

    def distribution(self, log: torch.Tensor | RankedObservation, classes: Decision = None) -> torch.Tensor:
        """Calibrated probabilities of the decision's entries: each entry's
        share of the classes it ranges over, under the decision's temperature.
        Leading batch dimensions are preserved.
        """
        return self._entries(log, classes, logarithmic=False)

    def log_distribution(self, log: torch.Tensor | RankedObservation, classes: Decision = None) -> torch.Tensor:
        """Log probabilities retaining underflowed mass, with optional batch dimensions."""
        return self._entries(log, classes, logarithmic=True)

    def _entries(self, log: torch.Tensor | RankedObservation, classes: Decision, *, logarithmic: bool) -> torch.Tensor:
        if isinstance(log, RankedObservation):
            log = log.logits
        if log.ndim == 0:
            raise ValueError("a decision's distribution requires a one-dimensional logit vector or rows of them")
        _ladder._check_real(log, "log weights")
        return self._shares(log, decision_key(classes), logarithmic)


class SecondLook:
    """An expert reading its input and ``views`` of it, averaging the readings."""

    def __init__(self, module: Module, views: Callable[[Any], list[Any]], count: int) -> None:
        self.module = module
        self.views = views
        self.manifest = replace(module.manifest,
                                module_id=f"{module.manifest.module_id}.second-look",
                                cost=module.manifest.cost * (count + 1))

    def invoke(self, value: Any) -> tuple[float, ...]:
        readings = np.asarray([invoke_scoped(self.module, v) for v in (value, *self.views(value))], dtype=np.float64)
        return tuple(_ask("mean_row", readings.reshape(-1), readings.shape[1]))
