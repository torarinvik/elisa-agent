"""Costs of experts.

Manifests declare the cost of one invocation in any unit the planner
compares consistently, such as floating-point operations.
"""

from __future__ import annotations

from dataclasses import replace

from nca.abi import Module


def costed(module: Module, cost: float, module_id: str | None = None) -> Module:
    """Declare ``cost`` (and optionally a new id) on ``module``'s manifest."""
    module.manifest = replace(module.manifest, cost=cost,
                              module_id=module_id or module.manifest.module_id)
    return module
