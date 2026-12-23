"""Capability gaps: the missing connectors that would complete a route
(THEORY §20.9).

When no route reaches a goal, a gap is a unary contract ``A → B`` such that
installing any expert with it lets the planner reach the goal. ``A`` must be
producible from the available types and the goal reachable from ``B``
(``NCA.gap_iff``); every candidate is confirmed by planning with a stand-in
for the missing expert, so the result agrees with the planner exactly, also
for experts with several inputs.

``repair`` closes gaps of any size: it finds a route needing the fewest
missing connectors (``NCA.Repair``), asks a supplied acquirer, such as a
learner whose result passed the upgrade gate, for each in turn, keeps what it
supplies, and searches again around any it refuses.

For an unreachable goal, ``repair`` with ``media`` invents an intermediate
type: a *medium* founded on the goal, a fresh content-addressed constructor
joined to the goal by identity connectors in both directions. Founding changes
no reachability among existing types and the medium is reachable exactly when
its founder is (``NCA.founded_keeps``, ``NCA.founded_medium``). A medium only
helps once it has members besides its founder, so the acquirer is asked to
connect every other type into it, pass after pass, until a pass adds none.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from itertools import starmap
from types import ModuleType
from typing import Any

from nca.abi import Contract, Manifest, Module, TypeId
from nca.objects import Constructor
from nca.planner.route_planner import Founding, Ranking, Reached, RoutePlanner, Wanted
from nca.planner.terms import Plan

Acquire = Callable[[Contract], Module | Sequence[Module] | None]
"""Returns an expert with the given contract, or ``None`` if it cannot. It may
return a sequence instead, the requested expert first, followed by companions
learned with it, such as the decoder learned with an encoder."""


@dataclass(frozen=True)
class Gap:
    contract: Contract
    route: Plan
    """The route found with a stand-in for the missing expert."""


@dataclass(frozen=True)
class Repaired:
    acquired: tuple[Module, ...]
    """Every expert supplied or founded, in order, including any the route
    does not use."""
    route: Plan
    requests: int


class Founder:
    """An identity connector between a medium and the type it is founded on."""

    def __init__(self, source: TypeId, target: TypeId, hub: TypeId) -> None:
        self.hub = hub
        self.manifest = Manifest(f"medium/{source}->{target}", "1", Contract((source,), target),
                                 cost=0.0, effects=frozenset())

    def invoke(self, value: Any) -> Any:
        return value


def medium(founder: TypeId) -> tuple[Constructor, Founder, Founder]:
    """A medium founded on ``founder``, with its connectors in and out; the
    same founder always gives the same medium."""
    constructor = Constructor("medium", "1.0.0", 0, f"A shared medium founded on {founder}: "
                              f"its values are those of {founder}.")
    hub = constructor.type()
    return constructor, Founder(founder, hub, hub), Founder(hub, founder, hub)


class _Missing:
    """A stand-in for an expert that does not exist yet; never invoked."""

    def __init__(self, contract: Contract) -> None:
        self.manifest = Manifest("kernel.gap", "0", contract, effects=frozenset())

    def invoke(self, *values: Any) -> Any:
        raise RuntimeError("a gap stand-in is never executed")


def gaps(modules: Sequence[Module], available: Sequence[TypeId], goal: TypeId,
         fuel: int = 8, arity: int = 1, *,
         priority: Callable[[Contract], float] | None = None,
         required: frozenset[int] = frozenset()) -> list[Gap]:
    """Every single expert ``(A₁, …, Aₙ) → B`` with ``n ≤ arity`` completing a
    route to ``goal``, with each ``Aᵢ`` producible and ``B`` consumed by some
    expert or the goal itself (``NCA.horn_gap_iff``), fewest inputs first and
    inputs in the order they are produced; empty if a route exists already.
    Optional finite priorities reorder candidates, highest first, with stable
    ties. They never remove a candidate or change its validity certificate.
    The scorer must not mutate the library or perform acquisition. ``required``
    restricts returned routes to those using the specified input positions;
    the set-based Horn theorem does not establish positional completeness."""
    if fuel <= 0 or any(not 0 <= i < len(available) for i in required):
        return []
    planner = RoutePlanner.available(modules)
    found = list(starmap(Gap, planner.gaps(available, goal, fuel, required, arity, _Missing)))
    if priority is None:
        return found
    with _refusals(planner.kernel):
        return [found[place] for place in planner.kernel.worth_order([float(priority(gap.contract)) for gap in found])]


def fewest_missing(modules: Sequence[Module], available: Sequence[TypeId], goal: TypeId,
                   missing: int, refused: frozenset[tuple[TypeId, TypeId]] = frozenset()
                   ) -> list[tuple[TypeId, TypeId]] | None:
    """The missing connectors along a route to ``goal`` needing the fewest of
    them, at most ``missing``, never one in ``refused``; ``None`` if none.

    A 0-1 breadth-first search over types: an installed ground expert steps
    from one of its inputs at no cost once its other inputs are producible,
    and a missing connector steps between any two types at cost one."""
    return RoutePlanner.available(modules).connectors(available, goal, missing, refused)


@contextmanager
def _refusals(kernel: ModuleType) -> Iterator[None]:
    try:
        yield
    except kernel.RepairError as error:
        raise ValueError({"Rank": "gap priorities must be finite",
                          "Another": "the acquired expert does not have the requested contract"}[error.variant]) from error


def repair(modules: Sequence[Module], available: Sequence[TypeId], goal: TypeId,
           acquire: Acquire, attempts: int, missing: int = 1, fuel: int = 8, *,
           media: Sequence[TypeId] | None = None, arity: int = 1,
           priority: Callable[[Contract], float] | None = None,
           required: frozenset[int] = frozenset()) -> Repaired | None:
    """Acquire connectors until a route reaches ``goal``: each round requests
    the connectors of a route needing the fewest missing ones, at most
    ``missing``, avoiding refused requests; at most ``attempts`` requests.
    With ``arity`` above one, single gaps with up to ``arity`` inputs are
    requested too, fewest inputs first: in place of the search when
    ``missing`` is one, and once it finds nothing otherwise.
    ``priority`` reorders the single-gap candidates. With ``missing > 1``
    it applies only to the fallback single-gap search, preserving the
    fewest-missing multi-step path. Learned scorers remain supplied policies.

    With ``media``, a medium is first founded on an unreachable goal that no
    existing medium reaches and grown over the types in ``media``; its
    requests are counted, and later goals share it. Required input positions
    are supported for single-gap repair without invented media.

    The kernel decides what is wanted next (``native/planner/repairs.elisa.inc``)."""
    if required and (missing != 1 or media is not None):
        raise ValueError("required positions need single-gap repair without media")
    if fuel <= 0 or any(not 0 <= i < len(available) for i in required):
        return None
    planner = RoutePlanner.available(modules)
    hubs = [module.hub for module in modules if isinstance(module, Founder)]
    acquired: list[Module] = []

    def installed(experts: Sequence[Module]) -> None:
        planner.install(experts)
        acquired.extend(experts)

    with _refusals(planner.kernel):
        repairing = planner.repairing(available, goal, fuel, required, attempts, missing, arity, priority is not None,
                                      media, hubs)
        while True:
            turn = repairing.next()
            match turn:
                case Wanted():
                    supplied = acquire(turn.contract)
                    if supplied is None:
                        repairing.refused()
                        continue
                    installed(supplied if isinstance(supplied, Sequence) else (supplied,))
                    repairing.supplied()
                case Ranking():
                    assert priority is not None
                    repairing.ranked([float(priority(contract)) for contract in turn.contracts])
                case Founding():
                    constructor, into, out = medium(goal)
                    installed((into, out))
                    repairing.founded(constructor.type())
                case Reached():
                    return Repaired(tuple(acquired), turn.route, turn.requests)
                case _:
                    return None
