"""Experts read through temperatures that Elisa fits to held-out observations and keeps (``native/ladder``)."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping, MutableMapping, Sequence
from dataclasses import replace
from typing import Any

from nca import ladder as _ladder
from nca.abi import Module
from nca.buffers import copied, doubles, flat, in_rows, room, wholes
from nca.effects import invoke_scoped
from nca.held import Held
from nca.ladder import Decision, DecisionKey, RankedObservation, _ask, _floating, _packed, _real, decision_key

# What reads rows and decides by that reading in one call, for the types that keep the reading's own numbers.
_READ_ALONG = {"d": "rung_own_risks", "f": "rung_own_risks_f32"}


_LABELS = "calibration needs nonempty values and one integer label per value"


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


def _weights(output: Any) -> memoryview:
    """An expert's output as a vector of binary64 weights."""
    masked = getattr(output, "mask", None)
    if masked is not None and masked.any():
        raise ValueError("expert output must not contain masked weights")
    try:
        weights = doubles(output)
    except TypeError as error:
        raise ValueError("expert output must contain real-valued weights") from error
    if weights.ndim != 1:
        raise ValueError("expert output must be a one-dimensional weight vector")
    return weights


def all_weights(module: Module, values: Sequence[Any]) -> list[memoryview]:
    """What an expert gives for each value, asked in their order, as vectors of binary64 weights."""
    return [_weights(invoke_scoped(module, value)) for value in values]


class Rung(Held, decided=("temperature",)):
    """An expert read through temperatures fitted on held-out labeled inputs:
    one for its full output and one for each restricted decision it serves."""

    def __init__(self, module: Module, temperatures: Mapping[DecisionKey, float] | None = None,
                 held_out: tuple[Any, Any] | None = None) -> None:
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
    def held_out(self) -> tuple[memoryview, memoryview] | None:
        """The observations and labels that decisions are fitted to, as copies."""
        known = _ask("rung_observations", self._kept)
        if not len(known["labels"]):
            return None
        return in_rows(doubles(known["logs"]), len(known["labels"]), known["width"]), wholes(known["labels"])

    @held_out.setter
    def held_out(self, held_out: tuple[Any, Any] | None) -> None:
        logs, labels = (doubles(held_out[0]), wholes(held_out[1])) if held_out is not None else (room("d", 0, 0), room("q", 0))
        self._kept = _ask("observing_rung", self._kept, flat(logs), logs.shape[1], flat(labels))

    def __getstate__(self) -> dict[str, Any]:
        held_out = self.held_out
        return {**{name: value for name, value in vars(self).items() if name != "_kept"},
                "temperatures": dict(self.temperatures),
                "held_out": None if held_out is None else tuple(numbers.tolist() for numbers in held_out)}

    def __setstate__(self, state: Mapping[str, Any]) -> None:
        self._kept = _ask("open_rung")
        for name, value in state.items():
            # Rungs that were saved earlier also have two caches of this kind.
            if not name.startswith("_missing_"):
                setattr(self, name, value)

    @property
    def cost(self) -> float:
        return self.module.manifest.cost

    def observe(self, value: Any) -> memoryview:
        """Binary64 log-probabilities with a smallest-positive numerical floor."""
        return self.observe_ranked(value).logits

    def observe_ranked(self, value: Any) -> RankedObservation:
        """Observe once while retaining exact binary64 weight ordering."""
        weights = _weights(invoke_scoped(self.module, value))
        logs = room("d", len(weights))
        _ask("observed_logs", weights, logs)
        return RankedObservation(logs, tuple(weights.tolist()))

    def calibrate(self, values: Sequence[Any], labels: Any) -> None:
        """Replace held-out observations and temperature only after fitting succeeds."""
        try:
            targets = copied(wholes(labels))
        except OverflowError as error:
            raise ValueError("calibration labels must be valid class indices") from error
        except (TypeError, ValueError) as error:
            raise ValueError(_LABELS) from error
        if targets.ndim != 1 or not len(targets) or len(targets) != len(values):
            raise ValueError(_LABELS)
        observations = doubles([self.observe(value) for value in tuple(values)])
        self._kept = _ask("fit_rung", flat(observations), observations.shape[1], targets)

    def temperature(self, classes: Decision = None) -> float:
        """Temperature of the decision over ``classes``, fitted on first use on
        the held-out inputs whose label is among them, by the likelihood of
        the label's entry."""
        found: float = _ask("rung_temperature", self._kept, *_packed(decision_key(classes)))
        return found

    def _shares(self, log: memoryview, key: DecisionKey, logarithmic: bool) -> memoryview:
        classes, sizes = _packed(key)
        width, narrow = log.shape[-1], (log.format or "B")[-1] == "f"
        output = room("f" if narrow and not logarithmic else "d", *log.shape[:-1], len(sizes) or width)
        if narrow:
            _ask("rung_log_shares_f32" if logarithmic else "rung_shares_f32", self._kept, flat(log), width, classes, sizes,
                 flat(output))
        else:
            _ask("rung_shares", self._kept, _ladder._logs(log, key), width, classes, sizes, logarithmic, flat(output))
        return output

    def slopes(self, log: Any, wanted: Any, classes: Decision = None, *, logarithmic: bool = False) -> memoryview:
        """How a result changes with each log weight, from how it changes with the entries of ``distribution`` (or of
        ``log_distribution``), which is ``wanted``: what a caller needs who learns through a reading by gradients."""
        rows, asked, key = _real(log, "log weights"), doubles(wanted), decision_key(classes)
        output = room("d", *rows.shape)
        _ask("shares_back", _ladder._logs(rows, key), rows.shape[-1], *_packed(key), self.temperature(key), flat(asked),
             logarithmic, flat(output))
        return output

    def risk_slopes(self, log: Any, wanted: Any, classes: Decision = None, *, ordering: Any = None) -> memoryview:
        """The same from how a result changes with the risks of ``risk_batch``, which decides by ``ordering`` if it is given."""
        rows, asked, key = _real(log, "log weights"), doubles(wanted), decision_key(classes)
        choosers = _ladder._choosers(self.reading(rows) if ordering is None else _real(ordering, "ordering weights"), key)
        output = room("d", *rows.shape)
        _ask("risks_back", _ladder._logs(rows, key), choosers, rows.shape[-1], *_packed(key), self.temperature(key), flat(asked),
             flat(output))
        return output

    def _reads_plainly(self) -> bool:
        """Whether the kernel may read along with the risk, since nobody replaced ``reading``."""
        return type(self).reading is Rung.reading and "reading" not in vars(self)

    def reading(self, log: Any) -> memoryview:
        """Numerical probabilities; ranked ordering remains on the observation."""
        return self._entries(log, None, logarithmic=False)

    def read(self, value: Any, classes: Decision, ranked: bool
             ) -> tuple[RankedObservation, memoryview, float | None]:
        """Observe a value once: what was seen, its reading, and the risk of a decision, or None where no held-out label
        tells how to calibrate it. ``ranked`` decides by the original weights, and otherwise the reading decides."""
        weights = _weights(invoke_scoped(self.module, value))
        logs, reading = room("d", len(weights)), room("d", len(weights))
        risk = _ask("rung_read", self._kept, weights, *_packed(decision_key(classes)), ranked, logs, reading)
        return (RankedObservation(logs, tuple(weights.tolist())), reading,
                None if risk < 0 else risk)

    def risk(self, log: Any, classes: Decision = None, *, reading: Any = None) -> float:
        """Calibrated error probability for one observation over ``classes``.

        A ranked observation chooses the winning class by its original weights;
        log weights choose from their numerical reading. Consumers must use the
        same choice: the numerical reading can contain ties. The optional
        ``reading`` reuses the numerical reading of this observation; callers
        must supply the reading for this observation and calibration.
        """
        key = decision_key(classes)
        if isinstance(log, RankedObservation):
            rows, choosers = log.logits, doubles(log.weights)
        else:
            rows = _real(log, "log weights")
            if rows.ndim != 1:
                raise ValueError("decision risk requires a one-dimensional logit vector")
            if reading is None and rows.format in _READ_ALONG and self._reads_plainly():
                output = room("d", 1)
                _ask(_READ_ALONG[rows.format], self._kept, rows, len(rows), *_packed(key), output)
                return float(output[0])
            weights = _real(self.reading(rows) if reading is None else reading, "reused reading")
            if weights.shape != rows.shape:
                raise ValueError("reused reading must match the observation's shape")
            choosers = _ladder._choosers(weights, key)
        found: float = _ask("rung_risk", self._kept, _ladder._logs(rows, key), choosers, *_packed(key))
        return found

    def risk_batch(self, log: Any, classes: Decision = None, *, reading: Any = None, ordering: Any = None) -> memoryview:
        """Calibrated decision risks for logits with leading batch dimensions, in binary64.

        Selection follows the numerical reading unless original ordering weights
        are supplied. A supplied reading must belong to the same observation and
        calibration; ordering weights must belong to the same observation and
        be floating-point values used by the consumer for its selection. Supply
        at most one of them.
        """
        rows, key = _real(log, "log weights"), decision_key(classes)
        if rows.ndim < 2 or rows.shape[-1] == 0:
            raise ValueError("batched risk requires logits with a nonempty final dimension")
        if reading is not None and ordering is not None:
            raise ValueError("supply either a reused reading or ordering weights")
        supplied = ordering if ordering is not None else reading
        output = room("d", *rows.shape[:-1])
        if supplied is None and rows.format in _READ_ALONG and self._reads_plainly():
            _ask(_READ_ALONG[rows.format], self._kept, flat(rows), rows.shape[-1], *_packed(key), flat(output))
            return output
        weights = _real(self.reading(rows) if supplied is None else supplied, "reused reading or ordering")
        if weights.shape != rows.shape:
            raise ValueError("reused reading or ordering must match the observation's shape")
        if ordering is not None and not _floating(weights):
            raise ValueError("ordering weights must use a floating-point type")
        _ask("rung_risks", self._kept, _ladder._logs(rows, key), _ladder._choosers(weights, key), rows.shape[-1],
             *_packed(key), flat(output))
        return output

    def distribution(self, log: Any, classes: Decision = None) -> memoryview:
        """Calibrated probabilities of the decision's entries: each entry's
        share of the classes it ranges over, under the decision's temperature.
        Leading batch dimensions are preserved.
        """
        return self._entries(log, classes, logarithmic=False)

    def log_distribution(self, log: Any, classes: Decision = None) -> memoryview:
        """Log probabilities retaining underflowed mass, with optional batch dimensions."""
        return self._entries(log, classes, logarithmic=True)

    def _entries(self, log: Any, classes: Decision, *, logarithmic: bool) -> memoryview:
        rows = log.logits if isinstance(log, RankedObservation) else _real(log, "log weights")
        if rows.ndim == 0:
            raise ValueError("a decision's distribution requires a one-dimensional logit vector or rows of them")
        return self._shares(rows, decision_key(classes), logarithmic)


class SecondLook:
    """An expert reading its input and ``views`` of it, averaging the readings."""

    def __init__(self, module: Module, views: Callable[[Any], list[Any]], count: int) -> None:
        self.module = module
        self.views = views
        self.manifest = replace(module.manifest,
                                module_id=f"{module.manifest.module_id}.second-look",
                                cost=module.manifest.cost * (count + 1))

    def invoke(self, value: Any) -> tuple[float, ...]:
        readings = doubles([invoke_scoped(self.module, v) for v in (value, *self.views(value))])
        return tuple(_ask("mean_row", flat(readings), readings.shape[1]))
