"""Cached constructors for structural tree-shape prior automata."""

from __future__ import annotations

from collections.abc import Mapping
from functools import lru_cache
from typing import Any

from nca.buffers import doubles, in_rows, room, wholes
from nca.priors import ArityPrior, _kernel


def _unit_weights(shape: Mapping[str, Any]) -> ArityPrior:
    """The automaton of a shape that the kernel made, whose edges all weigh one."""
    transitions, final = wholes(shape["transitions"]), doubles(shape["final"])
    return ArityPrior((0, 1, 2), in_rows(transitions, len(final), 3), room("d", len(final), 3), final, shape["start"])


@lru_cache(maxsize=32)
def format_prior(length: int) -> ArityPrior:
    """Unit-weight prefix counter as a prior automaton for a fixed length."""
    if not isinstance(length, int) or length < 1:
        raise ValueError("length must be a positive integer")
    return _unit_weights(_kernel().counter_shape(length))


@lru_cache(maxsize=32)
def complete_prior(length: int) -> ArityPrior | None:
    """Unit-weight complete binary skeleton prior inferred from length (§27.4).

    Leaves may be constants or unary negations of constants. Unsupported
    lengths return None. This is a structural prior, not a reader calibration.
    """
    if not isinstance(length, int) or length < 1:
        raise ValueError("length must be a positive integer")
    shape = _kernel().complete_shape(length)
    return None if shape is None else _unit_weights(shape)


@lru_cache(maxsize=16)
def height_prior(height: int) -> ArityPrior:
    """Unit-weight prefix trees of height at most ``height`` (§27.4).

    Height counts edges; a constant has height zero. Unlike the complete-tree
    prior, branches may end early and unary nodes may occur at any level.
    """
    if not isinstance(height, int) or height < 0:
        raise ValueError("height must be a nonnegative integer")
    shape = _kernel().bounded_shape(height)
    if shape is None:
        raise ValueError("the automaton of this height is too large to keep")
    return _unit_weights(shape)
