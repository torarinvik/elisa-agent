"""Refusals of the decoding kernel as Python's exceptions, and the risks that it takes from log weights."""

from __future__ import annotations

from collections.abc import Callable
from functools import lru_cache, partial
from typing import Any

from nca.native import required

_kernel: Callable[[], Any] = lru_cache(maxsize=None)(partial(required, "decoding"))
"""The native module that decodes, asked for when it is first needed."""


def risk_from_log_weight(weight: float, log_z: float) -> float:
    """Complement of a normalized log weight, stable near probability one."""
    try:
        return _kernel().weight_risk(weight, log_z)
    except _kernel().DecodingError as error:
        raise _native_refusal(error, "sequence risk",
                              Overflow="sequence risk requires a finite normalizer and finite or zero weight") from None


def risk_from_partition(chosen: float, alternative: float) -> float:
    """Normalize separately summed selected and alternative log weights."""
    try:
        return _kernel().partition_risk(chosen, alternative)
    except _kernel().DecodingError as error:
        raise _native_refusal(error, "sequence risk",
                              Overflow="sequence risk requires finite or negative-infinite log weights") from None


class _PartitionArithmeticError(ValueError):
    """A partition could not be represented with the required local precision."""


class _WeightArithmeticError(ValueError):
    """A sequence weight could not be represented accurately."""


class _MarginalPrecisionError(ValueError):
    """A decoder produced visibly invalid marginal probabilities."""


_REFUSALS: dict[str, tuple[type[ValueError], str]] = {
    "Overflow": (ValueError, "{} arithmetic is not finite"),
    "Marginals": (_MarginalPrecisionError, "decoder marginals are not normalized; numerical precision was lost"),
    "Unavailable": (_MarginalPrecisionError, "{} unavailable despite nonzero mass"),
    "Partition": (_PartitionArithmeticError, "{} partition arithmetic is not finite or loses precision"),
    "Weight": (_WeightArithmeticError, "sequence log weight arithmetic is not finite or loses precision"),
    "Excess": (ValueError, "sequence risk selected weight exceeds the normalizer"),
    "NoMass": (ValueError, "{} requires positive total mass"),
    "Rejected": (ValueError, "sequence must be accepted by the arity alphabet"),
    "Incomparable": (ValueError, "prior evidence normalizers are too large for reliable subtraction"),
    "Uncentred": (ValueError, "prior normalizer rescaling is not finite or loses precision"),
    "Uncertified": (ValueError, "requires a successful result for the current rows"),
}


def _native_refusal(error: RuntimeError, context: str, **messages: str) -> ValueError:
    """The exception for a kernel's ``DecodingError`` while CONTEXT was computed, which MESSAGES may word by variant."""
    variant = getattr(error, "variant", None) or ""
    kind, message = _REFUSALS.get(variant, (ValueError, "{} inputs are malformed"))
    return kind(messages.get(variant, message.format(context)))
