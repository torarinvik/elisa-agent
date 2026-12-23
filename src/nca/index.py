"""Installed modules in their order, and contracts whose variables no other has."""

from __future__ import annotations

import itertools

from nca.abi import Binding, Contract, ScopedName, Term, TypeId, Var, parse_type, substitute
from nca.planner.route_planner import ProducerIndex as ProducerIndex


_fresh = itertools.count()


def rename_apart(contract: Contract, binding: Binding) -> tuple[dict[str, ScopedName], tuple[Term, ...], Term]:
    """Fresh names and renamed input/output terms for a contract instance."""
    instance = contract.instance(binding)
    tag = next(_fresh)
    renaming = {v: ScopedName(v, tag) for v in sorted(instance.variables)}
    terms = {v: Var(r) for v, r in renaming.items()}

    def renamed(type_id: TypeId) -> Term:
        return substitute(parse_type(type_id), terms)

    return renaming, tuple(renamed(t) for t in instance.inputs), renamed(instance.output)
