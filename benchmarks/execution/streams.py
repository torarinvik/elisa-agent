"""Sustained forms of the planned execution controls in ``planning``.

Each runs the control of the same name in ``planning`` with sixteen times the
work per crossing: 4,096 observations, items or leaves instead of 256. The
test experts answer in about 18 ns an application, so a 256-step crossing
hands Elisa 10 to 90 µs of work, against a fixed cost of about 0.35 µs for
the generated binding and the gate's clock before any Python runs. Run with
``benchmarks/episode_cpu.py execution.streams:<name> --kernel episodes
--entry <entry>`` and ``PYTHONPATH`` naming the ``benchmarks`` folder, with
the libraries the ``planning`` control needs.
"""

from __future__ import annotations

from collections.abc import Callable

import planning

SCALE = 16
Checked = tuple[Callable[[], int], Callable[[], None]]


def witness_execution() -> Checked:
    """A planner-selected chain over 4,096 observations (``run_witness``)."""
    return planning.witness_execution(SCALE)


def prepared_witness_execution() -> Checked:
    """The same chain from a prepared snapshot of its witness and terms (``run_prepared_witness``)."""
    return planning.witness_execution(SCALE, prepared=True)


def batched_witness_execution() -> Checked:
    """Sixteen batches of the 256-observation chain in one crossing (``run_prepared_witness_batches``)."""
    return planning.witness_execution(1, prepared=True, batches=SCALE)


def graph_execution() -> Checked:
    """A fork and join over 4,096 observations, planned each call (``run_graph``)."""
    return planning.graph_execution(SCALE)


def prepared_graph_execution() -> Checked:
    """The same join from a compiled tape (``run_prepared_graph``)."""
    return planning.prepared_graph_execution(SCALE)


def polymorphic_graph_execution() -> Checked:
    """The same compiled join declared polymorphically (``run_prepared_graph``)."""
    return planning.polymorphic_graph_execution(SCALE)


def sequence_execution() -> Checked:
    """A ground map body over 4,096 items (``run_sequence_map``)."""
    return planning.sequence_execution(SCALE)


def nested_sequence_execution() -> Checked:
    """A two-expert graph over 4,096 leaves of a ragged sequence (``run_nested_map``)."""
    return planning.nested_sequence_execution(SCALE)


def computed_sequence_execution() -> Checked:
    """A computed sequence of 4,096 items and its map (``run_computed_map``)."""
    return planning.computed_sequence_execution(SCALE)


def polymorphic_sequence_execution() -> Checked:
    """The same with a polymorphic source and body (``run_computed_map``)."""
    return planning.polymorphic_sequence_execution(SCALE)


def nested_computed_sequence_execution() -> Checked:
    """Two computed branches of 4,096 items in all, both mapped (``run_computed_map``)."""
    return planning.nested_computed_sequence_execution(SCALE)


def computed_inner_sequence_execution() -> Checked:
    """Sixty-four source calls and a two-expert body for each of 4,096 leaves (``run_inner_computed_map``)."""
    return planning.computed_inner_sequence_execution(SCALE)


def graph_map_execution() -> Checked:
    """A computed map feeding a join for 4,096 observations (``run_graph_maps``)."""
    return planning.graph_map_execution(SCALE)
