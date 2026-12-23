"""Depth-bounded search over a cyclic library with joins and callable slots."""

from __future__ import annotations

import sys
from array import array
from collections.abc import Callable, Iterable, Mapping, Sequence
from typing import TYPE_CHECKING, Any
from dataclasses import dataclass
from itertools import pairwise
from pathlib import Path

from nca.abi import Calls, Contract, Manifest, Module, Slot
from nca.planner import Plan

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tests"))
from reference import planning_reference, pricing_reference, requests_reference  # noqa: E402

if TYPE_CHECKING:
    from nca.planner.wanting import Watching


@dataclass
class Declaration:
    manifest: Manifest

    @property
    def identity(self) -> str:
        return self.manifest.ref

    def invoke(self) -> None:
        raise AssertionError("search must never invoke a module")


def library(*, generic: bool = False) -> list[Module]:
    modules: list[Module] = []

    def add(inputs: tuple[str, ...], output: str, cost: float, slots: tuple[Slot, ...] = (),
            calls: tuple[Calls, ...] = ()) -> None:
        modules.append(Declaration(Manifest(f"m{len(modules)}", "1", Contract(inputs, output, slots),
                                            cost, calls)))

    def name(i: int) -> str:
        return f"t{i % 32}" + ("[?item]" if generic else "")

    for i in range(32):
        add((name(i),), name(i+1), 1.)
        add((name(i), name(i+1)), name(i+5), .5)
        add((name(i),), name(i+4), 2., (((name(i%4),), name(i%4+1)),), (Calls(0., .125),))
    return modules


def batched() -> tuple[Callable[[], int], Callable[[], None]]:
    """Price 32 lengths of one request over a kept library."""
    return _priced(("t0",), frozenset(), 32)


def specialized() -> tuple[Callable[[], int], Callable[[], None]]:
    """Resolve the parameter of every contract from a nested goal."""
    return _priced(("t0[pair[a,b]]",), frozenset(), 32, generic=True)


def constrained() -> tuple[Callable[[], int], Callable[[], None]]:
    """Require both occurrences of t0 and the third position, t1."""
    return _priced(("t0", "t0", "t1"), frozenset({0, 1, 2}), 8)


def _priced(available: tuple[str, ...], required: frozenset[int], count: int, *,
            generic: bool = False) -> tuple[Callable[[], int], Callable[[], None]]:
    modules = library(generic=generic)
    goal = "t24[pair[a,b]]" if generic else "t24"
    lengths = array("q", range(1, count + 1))
    expected = [[(reference[0], reference[1], 0.)] for length in lengths
                if (reference := pricing_reference.plan_min(modules, available, goal, length, 12, required=required))]
    return _price_batch(modules, [(available, goal)], lengths, [expected], required=[required])


def _price_batch(modules: list[Module], requests: list[tuple[tuple[str, ...], str]], lengths: Sequence[int],
                 expected: list[list[list[tuple[Plan, float, float]]]], *, required: Sequence[frozenset[int]] = (),
                 rates: Callable[[], Sequence[float]] = tuple, max_error: float | None = None,
                 ) -> tuple[Callable[[], int], Callable[[], None]]:
    """Ask a kept library for the prices of the same written requests again, with the plans at each."""
    from nca.planner import PlannedPrices, RoutePlanner, RouteRequests

    planner, written = RoutePlanner.available(modules), RouteRequests(requests, required)
    latest: list[PlannedPrices] = []

    def run() -> int:
        latest[:] = [planner.prices(written, lengths, 12, rates=rates(), max_error=max_error)]
        return len(requests) * len(lengths)

    def check() -> None:
        if [[latest[0].options(request, query) for query in range(len(lengths))]
                for request in range(len(requests))] != expected:
            raise RuntimeError("the prices disagree with the reference search")

    return run, check


def single() -> Callable[[], int]:
    """Include declaration packing and Python plan construction on every request."""
    from itertools import cycle

    from nca.optimize import plan_min

    modules = library()
    requests = []
    for length in range(1, 33):
        reference = pricing_reference.plan_min(modules, ("t0",), "t24", length, 12)
        if reference is None:
            raise RuntimeError("missing reference plan")
        requests.append((length, reference[1]))
    schedule = cycle(requests)

    def run() -> int:
        length, cost = next(schedule)
        result = plan_min(modules, ("t0",), "t24", length, fuel=12)
        if result is None or result[1] != cost:
            raise RuntimeError("incorrect minimum cost")
        return 1

    return run


def pareto() -> tuple[Callable[[], int], Callable[[], None]]:
    """Find every plan worth its cost at eight lengths with fixed error rates."""
    modules = library()
    errors = {m.manifest.ref: (1, 6, 2)[i % 3] / 128 for i, m in enumerate(modules)}
    lengths = array("q", range(1, 9))
    fronts = [[(option.plan, option.cost, option.error) for option in
               pricing_reference.plan_pareto(modules, ("t0",), "t24", length, errors, fuel=12)] for length in lengths]
    rates = array("d", errors.values()) * len(lengths)
    return _price_batch(modules, [(("t0",), "t24")], lengths, [fronts], rates=lambda: rates)


def _joins() -> list[Module]:
    modules: list[Module] = [
        Declaration(Manifest(str(i), "1", Contract(("x[?a]", "y[?a]"), f"z[t{i}]")))
        for i in range(8)]
    modules.append(Declaration(Manifest("finish", "1", Contract(("z[?b]",), "goal"))))
    return modules


def batched_installation() -> tuple[Callable[[], int], Callable[[], None]]:
    """Install the library and plan 256 distinct scopes, whose requests are written once, in one call."""
    return _installation_batch(256, decode=False)


def decoded_installation() -> tuple[Callable[[], int], Callable[[], None]]:
    """Write 256 requests, plan them and build all Python plans in the timed batch."""
    return _installation_batch(256, decode=True)


def route_batch() -> tuple[Callable[[], int], Callable[[], None]]:
    """Answer 256 written requests again over a library that is kept."""
    return _installation_batch(256, decode=False, kept=True)


def _installation_batch(count: int, *, decode: bool, kept: bool = False) -> tuple[Callable[[], int], Callable[[], None]]:
    from nca.planner import plan, PlannedRoutes, RoutePlanner, RouteRequests

    modules = _joins()
    requests = [(tuple(f"{name}[t{i}]" for name in ("x", "y") for i in range(first, first + 7)), "goal")
                for first in range(count)]
    expected = [plan(modules, *request, fuel=3) for request in requests]
    if any(plan is None or plan in expected[max(0, i - 8):i] for i, plan in enumerate(expected)):
        raise RuntimeError("expected a distinct witness for each scope")
    written, planner = RouteRequests(requests), RoutePlanner.available(modules)
    latest: list[PlannedRoutes] = []

    def run() -> int:
        library = planner if kept else RoutePlanner.available(modules)
        latest[:] = [library.routes(RouteRequests(requests) if decode else written, 3)]
        if decode:
            list(latest[0])
        return count

    def check() -> None:
        if list(latest[0]) != expected:
            raise RuntimeError("the batch disagrees with planning each request alone")

    return run, check


def all_subsets() -> Callable[[], int]:
    """Price every subset of eight input pairs."""
    return _subsets([bits | bits << 8 for bits in range(256)])


def independent_inputs() -> Callable[[], int]:
    """Price every independent subset of the sixteen inputs."""
    return _subsets(range(1 << 16))


def _subsets(subsets: Sequence[int]) -> Callable[[], int]:
    from nca.planner import RoutePlanner

    available = tuple(f"{name}[t{i}]" for name in ("x", "y") for i in range(8))
    planner, places = RoutePlanner.available(_joins()), range(len(available))
    lengths = array("q", [1]) * len(subsets)
    masks = bytes((bits >> i) & 1 for bits in subsets for i in places)
    # Exactly one join and one finish are necessary and sufficient for any matched pair.
    expected = array("d", (2. if bits & (bits >> 8) else -1. for bits in subsets)).tobytes()
    costs = array("d", bytes(8 * len(subsets)))
    planner.subset_prices(available, "goal", places, masks, lengths, 3, costs=costs)
    if array("d", (-1. if cost != cost else cost for cost in costs)).tobytes() != expected:
        raise RuntimeError("incorrect prices for changing inputs")
    reference = costs.tobytes()

    def run() -> int:
        if planner.subset_prices(available, "goal", places, masks, lengths, 3, costs=costs).tobytes() != reference:
            raise RuntimeError("incorrect prices for changing inputs")
        return len(subsets)

    return run


def competing() -> tuple[Callable[[], int], Callable[[], None]]:
    """Find the first of 64 producers whose costs tie, for 32 lengths."""
    rules: list[tuple[tuple[str, ...], str, float]] = [(("x[?a]",), "goal", 1.)]
    rules.extend((("source",), f"x[t{i}]", 0.) for i in range(32))
    rules.extend(((), f"x[t{i}]", 1.) for i in reversed(range(32)))
    rules.append(((), "source", 1.))
    modules: list[Module] = [Declaration(Manifest(str(i), "1", Contract(args, out), cost))
                             for i, (args, out, cost) in enumerate(rules)]
    lengths = array("q", range(1, 33))
    winner = pricing_reference.plan_min(modules, (), "goal", 1, 12)
    if winner is None:
        raise RuntimeError("missing reference plan")
    return _price_batch(modules, [((), "goal")], lengths, [[[(*winner, 0.)]] * len(lengths)])


def changing_risk() -> tuple[Callable[[], int], Callable[[], None]]:
    """Take the cheapest plan within an error bound at 16 lengths, each with error rates of its own."""
    modules = library()
    lengths = array("q", range(1, 17))
    rows = [{m.manifest.ref: (i + length) % 5 / 128 for i, m in enumerate(modules)} for length in lengths]
    rates = array("d", (rate for row in rows for rate in row.values()))
    return _price_batch(modules, [(("t0",), "t24")], lengths, [_within(modules, lengths, rows, .15)],
                        rates=lambda: rates, max_error=.15)


def _within(modules: list[Module], lengths: Sequence[int], rows: Iterable[Mapping[str, float]],
            limit: float) -> list[list[tuple[Plan, float, float]]]:
    """The reference's cheapest plan for ``t24`` within the limit at each length."""
    from nca.optimize import cheapest_within

    chosen = [cheapest_within(pricing_reference.plan_pareto(modules, ("t0",), "t24", length, rates, fuel=12), limit)
              for length, rates in zip(lengths, rows, strict=True)]
    return [[] if option is None else [(option.plan, option.cost, option.error)] for option in chosen]


def route_charges() -> Callable[[], int]:
    """Charge shared applications through maps and higher-order calls."""
    from nca.evidence import RiskProgram, rates, route_risk
    from nca.planner import Apply, Given, Map

    routes: list[Plan] = []
    bounds: dict[str, float] = {}
    for index in range(32):
        leaf = Declaration(Manifest(f"leaf{index}", "1", Contract(("a",), "b")))
        pair = Declaration(Manifest(f"pair{index}", "1", Contract(("a", "b"), "c")))
        outer = Declaration(Manifest(f"outer{index}", "1", Contract(("b",), "d", ((("a",), "c"),)),
                                     calls=(Calls(per_element=.125),)))
        for module in (leaf, pair, outer):
            bounds[module.identity] = (len(bounds) % 7 + 1) / 8192
        seed = Given("a")
        shared = Apply(leaf, (seed,))
        body = Apply(outer, (shared,), (Apply(pair, (seed, shared)),))
        routes.append(Map("a", body, Given("seq[a]")))
    lengths = array("q", range(1, 129))
    program = RiskProgram(routes)
    packed = program.pack(bounds)
    expected = array("d")
    for length in lengths:
        for route in routes:
            value = route_risk(route, rates(bounds, length), length)
            if value is None:
                raise RuntimeError("unpriced reference route")
            expected.append(value)
    output = array("d", [0.]) * len(expected)
    # These finite dyadic charges are exact. Compare every bit in bulk.
    reference = bytearray(expected)

    def run() -> int:
        program.evaluate(lengths, packed, out=output)
        if reference != output:
            raise RuntimeError("incorrect route charges")
        return len(output)

    return run


def package_risk() -> tuple[Callable[[], int], Callable[[], None]]:
    """Charge a composite's internal map and feed the entire table to search."""
    from nca.evidence import RiskProgram, rates
    from nca.objects import Composite
    from nca.packages import Export

    modules = library()
    members = [Declaration(Manifest(name, "1", Contract((source,), target), cost=.25))
               for name, source, target in [("source", "t0", "seq[a]"), ("body", "a", "b"),
                                           ("collect", "seq[b]", "t24")]]
    composite = Composite("alternative", "1", (), exports=(Contract(("t0",), "t24"),))
    modules.append(Export(composite, 0, members))
    bounds = {m.manifest.ref: (i % 3 + 1) / 512 for i, m in enumerate(modules[:-1])}
    bounds.update({m.identity: 1 / 128 for m in members})
    lengths = array("q", range(1, 17))
    expected = _within(modules, lengths, [rates(bounds, length) for length in lengths], .0625)
    if len({cost for options in expected for _, cost, _ in options}) < 2:
        raise RuntimeError("expected a length-dependent choice")
    program = RiskProgram.for_modules(modules)
    packed = program.pack(bounds)
    rows = program.evaluate(lengths, packed)
    return _price_batch(modules, [(("t0",), "t24")], lengths, [expected],
                        rates=lambda: program.evaluate(lengths, packed, out=rows), max_error=.0625)


def _route_batch(modules: list[Module], requests: list[tuple[tuple[str, ...], str]], fuel: int, *,
                 required: Sequence[frozenset[int]] = (), stable: bool = False,
                 ) -> tuple[Callable[[], int], Callable[[], None]]:
    """Install the library and plan the written requests in one call, with the plans at each."""
    from nca.planner import PlannedRoutes, RoutePlanner, RouteRequests

    index = planning_reference.ProducerIndex(modules)
    expected = [planning_reference.plan_stable(index, available, goal, fuel, places)[1] if stable
                else planning_reference._shallow(index, index.size, available, goal, fuel, places)
                for (available, goal), places in zip(requests, required or [frozenset[int]()] * len(requests))]
    written = RouteRequests(requests, required)
    latest: list[PlannedRoutes] = []

    def run() -> int:
        latest[:] = [RoutePlanner.available(modules).routes(written, fuel, stable=stable)]
        return len(requests)

    def check() -> None:
        if list(latest[0]) != expected:
            raise RuntimeError("the routes disagree with the reference search")

    return run, check


def shallow_routes() -> tuple[Callable[[], int], Callable[[], None]]:
    """Find a route under every subset of eight available types."""
    return _route_batch(library(), _type_subsets(), 12)


def stable_routes() -> tuple[Callable[[], int], Callable[[], None]]:
    """Find the shortest prefix of a shuffled library with a route, for the same subsets."""
    from random import Random

    modules = library()
    Random(37).shuffle(modules)
    return _route_batch(modules, _type_subsets(), 12, stable=True)


def _type_subsets() -> list[tuple[tuple[str, ...], str]]:
    return [(tuple(f"t{i}" for i in range(8) if bits >> i & 1), "t24") for bits in range(256)]


def required_arguments() -> tuple[Callable[[], int], Callable[[], None]]:
    """Use given positions in eight independent type families, for every subset of eight that can be met."""
    modules: list[Module] = []
    requests, required = [], []
    for family in range(8):
        a, b, c = f"a{family}", f"b{family}", f"c{family}"
        modules.append(Declaration(Manifest(f"combine{family}", "1", Contract((a, a, b), c))))
        for bits in range(256):
            if (bits & 15).bit_count() <= 2 and (bits >> 4).bit_count() <= 1:
                requests.append(((a,) * 4 + (b,) * 4, c))
                required.append(frozenset(i for i in range(8) if bits >> i & 1))
    return _route_batch(modules, requests, 4, required=required)


def generated_types() -> tuple[Callable[[], int], Callable[[], None]]:
    """Combine recursively generated outputs with a free input pattern, and sequences to map over."""
    modules: list[Module] = [
        Declaration(Manifest("wrap", "1", Contract(("?x",), "wrap[?x]"))),
        Declaration(Manifest("drop", "1", Contract(("wrap[?x]",), "goal"))),
        Declaration(Manifest("project", "1", Contract(("box[?x]",), "?x"))),
    ]
    available = tuple(f"t{i}" for i in range(16)) + tuple(f"box[seq[t{i}]]" for i in range(16))
    goals = [f"wrap[t{i}]" for i in range(16)] + [f"seq[wrap[t{i}]]" for i in range(16)] + ["goal", "missing"]
    return _route_batch(modules, [(available, goal) for goal in goals], 4)


def source_batch() -> tuple[Callable[[], int], Callable[[], None]]:
    """Plan 256 requests whose sources to map over change."""
    modules: list[Module] = [Declaration(Manifest("project", "1", Contract(("box[?x]",), "?x"))),
                             Declaration(Manifest("convert", "1", Contract(("?x",), "pair[?x,?x]")))]
    return _route_batch(modules, [(("seq[other]", f"box[seq[t{i}]]"), f"seq[pair[t{i},t{i}]]") for i in range(256)], 3)


def offers() -> tuple[Callable[[], int], Callable[[], None]]:
    """Find what 256 rows of evidence allow to ask of 72 signatures."""
    from nca.abi import Message
    from nca.planner.requests import RequestTemplates
    from nca.planner.route_planner import PlannedOffers

    templates = RequestTemplates(
        [Declaration(Manifest(f"r{i}", "1", Contract((f"box[s{i % 8}]", "?a"), f"pair[r{i},?a]"))) for i in range(64)]
        + [Declaration(Manifest(f"t{i}", "1", Contract(("?a", f"s{i}"), "tag[?a]"))) for i in range(8)])
    rows = [[f"box[s{(row + i) % 8}]" for i in range(3)] + [f"s{row % 8}"] for row in range(256)]
    expected = [[(found.request.type_id, tuple(place for _, place in found.request.inputs))
                 for found in requests_reference.candidates(
                     templates, [Message(kind, place, "observed") for place, kind in enumerate(row)], None)]
                for row in rows]
    latest: list[PlannedOffers] = []

    def run() -> int:
        latest[:] = [templates.offers(rows)]
        return len(rows)

    def check() -> None:
        found = latest[0]
        taken = iter(found.places)
        offered = iter([(found.planner.type_name(output), (next(taken), next(taken))) for output in found.outputs])
        if [[next(offered) for _ in row] for row in expected] != expected or next(offered, None) is not None:
            raise RuntimeError("the offers disagree with the reference")

    return run, check


def _scoped_source_workload() -> tuple[list[Module], list[tuple[tuple[str, ...], str, int]]]:
    modules: list[Module] = [
        Declaration(Manifest("wrap", "1", Contract(("?x",), "box[?x]"))),
        Declaration(Manifest("project", "1", Contract(("box[?x]",), "?x"))),
    ]
    requests: list[tuple[tuple[str, ...], str, int]] = []
    for index in range(128):
        source, target = f"s{index}", f"t{index}"
        modules.append(Declaration(Manifest(f"convert-{index}", "1", Contract((source,), f"box[{target}]"))))
        requests.extend([((f"box[seq[{source}]]",), f"seq[{target}]", depth) for depth in (3, 4)])
    return modules, requests


def indexed_source_batch() -> Callable[[], int]:
    """Accept changing typed request buffers and check the packed witnesses."""
    from nca.planner import MapPlanner

    modules, requests = _scoped_source_workload()
    registered = tuple(t for root, goal, _ in requests for t in (*root, goal))
    planner = MapPlanner(modules, registered)
    producer_index = planning_reference.ProducerIndex(modules)
    scenarios: list[tuple[array[int], array[int], bytes]] = []
    for group in (requests, requests[8:] + requests[:8]):
        givens = array("q", (planner.type_handle(root[0]) for root, _, _ in group))
        goals = array("q", (planner.type_handle(goal) for _, goal, _ in group))
        bounds = array("q", (value for row, (_, goal, depth) in enumerate(group)
                             for value in (row + 1, planner.type_handle(goal), depth)))
        reference = planner.run(givens, bounds).tobytes()
        expected = [planning_reference._shallow(producer_index, producer_index.size, root, goal, depth)
                    for root, goal, depth in group]
        if any(planner.result(i) != route for i, route in enumerate(expected)):
            raise RuntimeError("indexed source witnesses differ from recursive search")
        scenarios.append((givens, goals, reference))
    givens = array("q", [0]) * len(requests)
    bounds = array("q", (value for row, (_, _, depth) in enumerate(requests)
                         for value in (row + 1, 0, depth)))
    scenario = 0

    def run() -> int:
        nonlocal scenario
        source_handles, goal_handles, reference = scenarios[scenario]
        scenario ^= 1
        givens[:] = source_handles
        bounds[1::3] = goal_handles
        if planner.run(givens, bounds).tobytes() != reference:
            raise RuntimeError("changed packed indexed witnesses")
        return len(requests)

    return run


def witness_execution(scale: int = 1, prepared: bool = False,
                      batches: int = 1) -> tuple[Callable[[], int], Callable[[], None]]:
    """Run a planner-selected chain over 256 observations a scale with the native test expert.

    A prepared run snapshots the witness and its terms once instead of reading them each call.
    With several batches, one crossing runs that many independent batches of the prepared chain.
    """
    import os
    from pathlib import Path

    from nca.episodes import Expert, Packed, PlannedSession, Workspace

    library = Path(os.environ["NCA_BENCH_EXPERT"])
    steps = 256 * scale
    modules = [
        Declaration(Manifest("first", "1", Contract(("source",), "middle"))),
        Declaration(Manifest("second", "1", Contract(("middle",), "target"))),
    ]
    session = PlannedSession(
        [(modules[0], Expert(library, "source", "middle")),
         (modules[1], Expert(library, "middle", "target"))],
        ["source", "target"],
    )
    planner = session.planner
    planner.run(array("q", [planner.type_handle("source")]),
                array("q", [1, planner.type_handle("target"), 3]))
    observations = Packed(bytes([1]) * steps, array("q", range(1, steps + 1)))
    feedback = array("d", [-1.]) * steps
    workspace = Workspace(steps, 1)
    expected = bytes([1, 0]) * (steps // 2)
    stream = Packed(bytes([1]) * (steps * batches), array("q", range(1, steps * batches + 1)))
    stream_feedback = array("d", [-1.]) * (steps * batches)
    stream_ends = array("q", range(steps, steps * batches + 1, steps))
    stream_workspace = Workspace(steps * batches, 1)
    stream_counters = array("q", [0]) * (3 * batches)

    latest: list[Any] = [None]
    chain = session.prepare(0, steps=steps, input_type="source", output_type="target", capacity=1,
                            budget=2 * steps, confidence=1., workspace=workspace)

    def run() -> int:
        if batches > 1:
            latest[0] = chain.run_batches(stream, stream_ends, stream_feedback, stream_workspace,
                                          counters=stream_counters)
            return steps * batches
        if prepared:
            latest[0] = chain.run(observations, feedback)
        else:
            latest[0] = session.run(0, observations, input_type="source", output_type="target",
                                    capacity=1, budget=2 * steps, confidence=1.,
                                    feedback=feedback, workspace=workspace)
        return steps

    def check() -> None:
        result = latest[0]
        if batches > 1:
            if (list(result) != [2 * steps, 2 * steps, steps] * batches
                    or stream_workspace._storage != expected * batches):
                raise RuntimeError("unexpected result from the batched native test chain")
            return
        if (result.spent != 2 * steps or result.attempts != 2 * steps
                or result.accepted != steps or result.storage != expected):
            raise RuntimeError("unexpected result from the planned native test chain")

    return run, check


def graph_execution(scale: int = 1) -> tuple[Callable[[], int], Callable[[], None]]:
    """Execute a packed fork and join over 256 observations a scale with the native multiport test expert."""
    return _graph_execution(prepared=False, scale=scale)


def prepared_graph_execution(scale: int = 1) -> tuple[Callable[[], int], Callable[[], None]]:
    """Execute the same observations using a compiled graph and reused storage."""
    return _graph_execution(prepared=True, scale=scale)


def polymorphic_graph_execution(scale: int = 1) -> tuple[Callable[[], int], Callable[[], None]]:
    """Exercise the same prepared join using a polymorphic declaration."""
    return _graph_execution(prepared=True, polymorphic=True, scale=scale)


def _graph_execution(*, prepared: bool, polymorphic: bool = False, scale: int = 1) -> tuple[Callable[[], int], Callable[[], None]]:
    import os
    from pathlib import Path

    from nca.episodes import GraphSession, Packed, PortExpert, Result, Workspace

    library = Path(os.environ["NCA_BENCH_PORT_EXPERT"])
    expert = PortExpert(library)
    steps = 256 * scale
    if polymorphic:
        target = "joined[middle-a,middle-b]"
        join = Contract(("?left", "?right"), "joined[?left,?right]")
    else:
        target = "target"
        join = Contract(("middle-a", "middle-b"), target)
    session = GraphSession([
        (Declaration(Manifest("left", "1", Contract(("source-a",), "middle-a"))), expert),
        (Declaration(Manifest("right", "1", Contract(("source-b",), "middle-b"))), expert),
        (Declaration(Manifest("join", "1", join)), expert),
    ], ["source-a", "source-b"], [target])
    planner = session.planner
    planner.run(array("q", [planner.type_handle("source-a"), planner.type_handle("source-b")]),
                array("q", [2, planner.type_handle(target), 3]))
    data = bytes((i * 3) % 256 for i in range(2 * steps))
    observations = Packed(data, array("q", range(1, 2 * steps + 1)))
    scratch = bytearray(4)
    workspace = Workspace(steps, 2)
    expected = bytes(value ^ 1 for value in data)

    if prepared:
        graph = session.prepare(0, steps=steps, output_type=target, capacity=2,
                                intermediate_capacity=1, budget=3 * steps, confidence=1.,
                                scratch=scratch, workspace=workspace)

        def execute() -> Result:
            return graph.run(observations)
    else:
        def execute() -> Result:
            return session.run(0, observations, steps=steps, output_type=target,
                               capacity=2, intermediate_capacity=1, budget=3 * steps,
                               confidence=1., scratch=scratch, workspace=workspace)

    latest: list[Any] = [None]

    def run() -> int:
        latest[0] = execute()
        return steps

    def check() -> None:
        result = latest[0]
        if (result.spent != 3 * steps or result.attempts != 3 * steps
                or result.accepted != steps or result.storage != expected):
            raise RuntimeError("unexpected result from the planned graph")

    return run, check


def sequence_execution(scale: int = 1) -> tuple[Callable[[], int], Callable[[], None]]:
    """Run a ground map body over a framed sequence of 256 items a scale with the native test expert."""
    import os
    from pathlib import Path

    from nca.episodes import GraphSession, PortExpert

    library = Path(os.environ["NCA_BENCH_PORT_EXPERT"])
    expert = PortExpert(library)
    length = 256 * scale
    session = GraphSession([
        (Declaration(Manifest("first", "1", Contract(("source",), "middle"))), expert),
        (Declaration(Manifest("second", "1", Contract(("middle",), "target"))), expert),
    ], ["seq[source]"], ["seq[target]"])
    planner = session.planner
    planner.run(array("q", [planner.type_handle("seq[source]")]),
                array("q", [1, planner.type_handle("seq[target]"), 4]))
    size = (1).to_bytes(8, "little")
    source = length.to_bytes(8, "little") + b"".join(size + bytes([i % 256]) for i in range(length))
    prepared = session.prepare_sequence_map(
        0, input_element="source", output_element="target", element_capacity=1,
        budget=2 * length, confidence=1., scratch=bytearray(2), storage=bytearray(len(source)))

    latest: list[Any] = [None]

    def run() -> int:
        latest[0] = prepared.run(source)
        return length

    def check() -> None:
        result = latest[0]
        if (result.spent != 2 * length or result.attempts != 2 * length
                or result.written != len(source) or result.storage != source):
            raise RuntimeError("unexpected result from the planned sequence map")

    return run, check


def nested_sequence_execution(scale: int = 1) -> tuple[Callable[[], int], Callable[[], None]]:
    """Map a two-expert graph over the 256 leaves a scale of a ragged supplied sequence."""
    import os
    from pathlib import Path

    from nca.episodes import GraphSession, PortExpert

    expert = PortExpert(Path(os.environ["NCA_BENCH_PORT_EXPERT"]))
    source, target = "seq[seq[source]]", "seq[seq[target]]"
    session = GraphSession([
        (Declaration(Manifest("first", "1", Contract(("source",), "middle"))), expert),
        (Declaration(Manifest("second", "1", Contract(("middle",), "target"))), expert),
    ], [source], [target])
    planner = session.planner
    planner.run(array("q", [planner.type_handle(source)]),
                array("q", [1, planner.type_handle(target), 5]))

    def frame(items: list[bytes]) -> bytes:
        return len(items).to_bytes(8, "little") + b"".join(
            len(item).to_bytes(8, "little") + item for item in items)

    groups: list[bytes] = []
    for start in range(0, 256 * scale, 32):
        groups.extend((
            frame([]),
            frame([bytes([item % 256]) for item in range(start, start + 11)]),
            frame([bytes([item % 256]) for item in range(start + 11, start + 32)]),
        ))
    payload = frame(groups)
    steps = 256 * scale
    price = 2 * steps
    prepared = session.prepare_nested_map(
        0, output_type=target, leaf_capacity=1, budget=price, confidence=1.,
        scratch=bytearray(2), storage=bytearray(len(payload)))

    latest: list[Any] = [None]

    def run() -> int:
        latest[0] = prepared.run(payload)
        return steps

    def check() -> None:
        result = latest[0]
        if (result.spent != price or result.attempts != price
                or result.written != len(payload) or result.storage != payload):
            raise RuntimeError("unexpected result from the nested map")

    return run, check


def computed_sequence_execution(scale: int = 1) -> tuple[Callable[[], int], Callable[[], None]]:
    """Produce and map a sequence of 256 items a scale in one native call through the test experts."""
    return _computed_sequence_execution(polymorphic=False, scale=scale)


def polymorphic_sequence_execution(scale: int = 1) -> tuple[Callable[[], int], Callable[[], None]]:
    """Run the same compute and map workload with polymorphic source and body."""
    return _computed_sequence_execution(polymorphic=True, scale=scale)


def nested_computed_sequence_execution(scale: int = 1) -> tuple[Callable[[], int], Callable[[], None]]:
    """Compute two branches of unequal size and map both in one call."""
    return _computed_sequence_execution(polymorphic=True, nested=True, scale=scale)


def computed_inner_sequence_execution(scale: int = 1) -> tuple[Callable[[], int], Callable[[], None]]:
    """Run four distinct source calls a scale and a two-expert body for each of their 256 leaves."""
    import os
    from pathlib import Path

    from nca.episodes import GraphSession, PortExpert

    collect = PortExpert(Path(os.environ["NCA_BENCH_SEQUENCE_SOURCE"]))
    transform = PortExpert(Path(os.environ["NCA_BENCH_PORT_EXPERT"]))
    given, goal = "seq[box[source]]", "seq[seq[target]]"
    session = GraphSession([
        (Declaration(Manifest("collect", "1", Contract(("box[?item]",), "seq[?item]"))), collect),
        (Declaration(Manifest("first", "1", Contract(("?item",), "marked[?item]"))), transform),
        (Declaration(Manifest("second", "1", Contract(("marked[source]",), "target"))), transform),
    ], [given], [goal])
    planner = session.planner
    planner.run(array("q", [planner.type_handle(given)]),
                array("q", [1, planner.type_handle(goal), 5]))

    def frame(items: Sequence[bytes]) -> bytes:
        return len(items).to_bytes(8, "little") + b"".join(
            len(item).to_bytes(8, "little") + item for item in items)

    boundaries = (0, 32, 96, 168, 256)
    groups = [bytes(range(first, last)) for first, last in pairwise(boundaries)] * scale
    payload = frame(groups)
    expected = frame([frame([bytes([byte]) for byte in group]) for group in groups])
    leaves = boundaries[-1] * scale
    price = len(groups) + 2 * leaves
    capacity = 8 + 9 * max(map(len, groups))
    storage = bytearray(8 + len(groups) * (8 + capacity))
    prepared = session.prepare_inner_computed_map(
        0, input_element="source", output_element="target", element_capacity=1,
        source_capacity=capacity, inner_capacity=capacity, budget=price, confidence=1.,
        scratch=bytearray(max(map(len, groups))), storage=storage)

    latest: list[Any] = [None]

    def run() -> int:
        latest[0] = prepared.run(payload)
        return leaves

    def check() -> None:
        result = latest[0]
        if (result.spent != price or result.attempts != price or result.written != len(expected)
                or not result.storage.startswith(expected)):
            raise RuntimeError("unexpected result from the computed inner maps")

    return run, check


def graph_map_execution(scale: int = 1) -> tuple[Callable[[], int], Callable[[], None]]:
    """Feed a computed polymorphic map into an application of a join for 256 observations a scale."""
    import os
    from pathlib import Path

    from nca.episodes import GraphSession, Packed, PortExpert, Workspace

    collect = PortExpert(Path(os.environ["NCA_BENCH_SEQUENCE_SOURCE"]))
    transform = PortExpert(Path(os.environ["NCA_BENCH_PORT_EXPERT"]))
    inputs, target = ("box[source]", "side"), "done"
    session = GraphSession([
        (Declaration(Manifest("collect", "1", Contract(("box[?item]",), "seq[?item]"))), collect),
        (Declaration(Manifest("mark", "1", Contract(("?item",), "tag[?item]"))), transform),
        (Declaration(Manifest("summarize", "1", Contract(("seq[tag[source]]",), "summary"))), transform),
        (Declaration(Manifest("join", "1", Contract(("summary", "side"), target))), transform),
    ], inputs, [target])
    planner = session.planner
    planner.run(array("q", [planner.type_handle(kind) for kind in inputs]),
                array("q", [2, planner.type_handle(target), 5]))
    steps, items = 256 * scale, 4
    # The test source lowers its confidence for items that start with 254 or 255.
    rows = [(bytes((step + item) % 254 for item in range(items)), bytes([step % 256])) for step in range(steps)]
    data = b"".join(box + side for box, side in rows)
    ends = array("q", [end for step in range(steps) for end in ((items + 1) * step + items, (items + 1) * (step + 1))])
    observations = Packed(data, ends)
    expected = b"".join(bytes([items ^ 1]) + side for _, side in rows)
    price = steps * (items + 3)
    framed = 8 + 9 * items
    prepared = session.prepare_graph_maps(
        0, steps=steps, output_type=target, capacity=2, budget=price, confidence=1.,
        scratch=bytearray(items + 1 + framed + 1), map_scratch=bytearray(items + 1),
        workspace=Workspace(steps, 2), intermediate_capacity=1, map_capacity=framed,
        source_capacity=framed, leaf_capacity=1)

    latest: list[Any] = [None]

    def run() -> int:
        latest[0] = prepared.run(observations)
        return steps

    def check() -> None:
        result = latest[0]
        if (result.spent != price or result.attempts != price or result.accepted != steps
                or result.storage != expected):
            raise RuntimeError("unexpected result from the graph with a mapped argument")

    return run, check



def _computed_sequence_execution(*, polymorphic: bool, nested: bool = False, scale: int = 1) -> tuple[Callable[[], int], Callable[[], None]]:
    import os
    from pathlib import Path

    from nca.episodes import GraphSession, Packed, PortExpert

    collect = PortExpert(Path(os.environ["NCA_BENCH_SEQUENCE_SOURCE"]))
    transform = PortExpert(Path(os.environ["NCA_BENCH_PORT_EXPERT"]))
    length = 256 * scale
    middle = "marked[source]" if polymorphic else "middle"
    givens: tuple[str, ...]
    if nested:
        givens = ("box[source]", "other[source]")
        source_contract = Contract(("box[?item]", "other[?item]"), "seq[seq[?item]]")
        source_element, result_element = "seq[source]", "seq[target]"
    elif polymorphic:
        givens = ("box[source]",)
        source_contract = Contract(("box[?item]",), "seq[?item]")
        source_element, result_element = "source", "target"
    else:
        givens = ("bytes",)
        source_contract = Contract(givens, "seq[source]")
        source_element, result_element = "source", "target"
    body_contract = (Contract(("?item",), "marked[?item]") if polymorphic
                     else Contract(("source",), middle))
    goal = f"seq[{result_element}]"
    session = GraphSession([
        (Declaration(Manifest("collect", "1", source_contract)), collect),
        (Declaration(Manifest("first", "1", body_contract)), transform),
        (Declaration(Manifest("second", "1", Contract((middle,), "target"))), transform),
    ], givens, [goal])
    planner = session.planner
    planner.run(array("q", [planner.type_handle(kind) for kind in givens]),
                array("q", [len(givens), planner.type_handle(goal), 5 if nested else 4]))
    size = (1).to_bytes(8, "little")
    data = bytes(value % 256 for value in range(length))

    def frame(items: bytes) -> bytes:
        return len(items).to_bytes(8, "little") + b"".join(size + bytes([value]) for value in items)

    if nested:
        branches = frame(data[:93]), frame(data[93:])
        expected = (2).to_bytes(8, "little") + b"".join(
            len(branch).to_bytes(8, "little") + branch for branch in branches)
        observation = Packed(data, array("q", [93, length]))
    else:
        expected = frame(data)
        observation = Packed(data, array("q", [length]))
    price = 1 + 2 * length
    prepared = session.prepare_computed_map(
        0, input_element=source_element, output_element=result_element, element_capacity=1,
        budget=price, confidence=1., scratch=bytearray(length), sequence=bytearray(len(expected)),
        storage=bytearray(len(expected)), nested=nested)

    latest: list[Any] = [None]

    def run() -> int:
        latest[0] = prepared.run(observation)
        return length

    def check() -> None:
        result = latest[0]
        if (result.spent != price or result.attempts != price
                or result.written != len(expected) or result.storage != expected):
            raise RuntimeError("unexpected result from the planned computed map")

    return run, check


def changing_sources() -> Callable[[], int]:
    """Plan and inspect changing requests through the public convenience API."""
    from nca.planner import Apply, Given, Map, plan

    project = Declaration(Manifest("project", "1", Contract(("box[?x]",), "?x")))
    convert = Declaration(Manifest("convert", "1", Contract(("?x",), "pair[?x,?x]")))
    modules: list[Module] = [project, convert]
    cursor = 0

    def run() -> int:
        nonlocal cursor
        element = f"t{cursor}"
        cursor = (cursor + 1) % 32
        source = f"seq[{element}]"
        wrapped = f"box[{source}]"
        goal = f"seq[pair[{element},{element}]]"
        route = plan(modules, ("seq[other]", wrapped), goal, fuel=3)
        expected = Map(element, Apply(convert, (Given(element),), binding=(("x", element),)),
                       Apply(project, (Given(wrapped),), binding=(("x", source),)))
        if route != expected:
            raise RuntimeError("incorrect polymorphic map source or binding")
        return 1

    return run


def installed_inverse() -> Callable[[], int]:
    """Refit an installed stochastic model, including checking the output."""
    return inverse(installed=True)


def changing_inverse() -> Callable[[], int]:
    """Alternate observations on the installed model, packing paths on every fit."""
    return inverse(installed=True, changing=True)


def inverse(*, installed: bool = False, changing: bool = False) -> Callable[[], int]:
    """Fit a stochastic model, including the callback snapshot and result conversion."""
    from nca.planner.wanting import MaximumEntropy

    def transition(state: int, action: int) -> dict[int, float]:
        return {(state + action) % 12: .75, (state + action + 1) % 12: .25}

    def features(state: int) -> list[float]:
        return [float(state % 4 == i) for i in range(4)]

    learner = MaximumEntropy((-1, 0, 1), transition, features, spread=3.)
    paths = []
    for seed in range(8):
        states = [seed]
        moves = []
        for step in range(12):
            move = (seed + step * step) % 3 - 1
            states.append((states[-1] + move + int((step + seed) % 4 == 0)) % 12)
            moves.append(move)
        paths.append((states, moves))

    batch = learner.prepare(paths) if installed else None
    alternate = [(states, [(action + 2) % 3 - 1 for action in moves]) for states, moves in paths]
    changed = False

    def run() -> int:
        nonlocal changed
        changed = changing and not changed
        if batch is None:
            weights = learner.fit(paths, rate=.005, rounds=100)
        elif changing:
            weights = batch.fit(alternate if changed else paths, rate=.005, rounds=100)
        else:
            weights = batch.fit(rate=.005, rounds=100)
        reference = ((.3285794047546479, -.18887096429492095, .010252397018298007, -.1499608374780249)
                     if changed else
                     (-.43602788670662435, .16138658137834955, -.08783760940735595, .3624789147356308))
        if not all(abs(x - y) < 1e-10 for x, y in zip(weights, reference, strict=True)):
            raise RuntimeError("inverse planning disagrees with the stochastic reference")
        return 100

    return run


def _watching_model() -> tuple[Watching[int, int, int], tuple[int, ...], list[list[tuple[int, int, int]]]]:
    from nca.planner.wanting import Watching

    moves = (-1, 0, 1, 3)

    def transition(state: int, move: int) -> dict[int, float]:
        return {(state + move) % 31: .75, (state + move + 1) % 31: .25}

    def value(goal: int, state: int) -> float:
        return -float(min((goal - state) % 31, (state - goal) % 31)) / 10

    watcher = Watching(dict.fromkeys(range(12), 1.), moves, transition, value, sureness=.35, along=True)
    schedules = [[((index * 23) % 31, moves[(index**2 + 13 * index // 11 + offset) % 4], 1 + (index * 13) % 19)
                  for index in range(768)] for offset in range(2)]
    return watcher, moves, schedules


def expected_moves() -> tuple[Callable[[], int], Callable[[], None]]:
    """Predict from alternating posteriors without re-observing the query states."""
    return _forecasts(changing=False)


def changing_forecasts() -> tuple[Callable[[], int], Callable[[], None]]:
    """Include query label conversion as the forecast order changes."""
    return _forecasts(changing=True)


def infer_and_forecast() -> tuple[Callable[[], int], Callable[[], None]]:
    """Write changing posteriors and their forecasts into one shared buffer."""
    return _forecasts(changing=False, infer=True)


def _forecasts(*, changing: bool, infer: bool = False) -> tuple[Callable[[], int], Callable[[], None]]:
    watcher, moves, schedules = _watching_model()
    installed = watcher.prepare(schedules[0])
    queries = [(state, horizon) for state, _, horizon in schedules[0]]
    batches = (queries, queries[::-1] if changing else queries)
    packed = None if changing else memoryview(installed.encode_queries(queries)).toreadonly()
    weights, references = [], []
    for events, batch in zip(schedules, batches, strict=True):
        watcher.afresh()
        for event in events:
            watcher.seen(*event)
        weights.append(memoryview(array("d", watcher.weights().values())).toreadonly())
        references.append(array("d", (p for query in batch for p in watcher.expected(*query).values())))
    goals = len(weights[0]) if infer else 0
    storage = array("d", [-1.]) * (len(queries) * len(moves) + goals + 2)
    journal = memoryview(storage)
    output = journal[1 + goals:-1]
    inferred = journal[1:1 + goals]
    evidence = [memoryview(installed.encode(events)).toreadonly() for events in schedules] if infer else []
    schedule = 0

    def run() -> int:
        nonlocal schedule
        schedule = 1 - schedule
        current = installed.encode_queries(batches[schedule]) if packed is None else packed
        if infer:
            installed.posterior_into(inferred, evidence[schedule])
        installed.expected_into(output, current, inferred if infer else weights[schedule])
        return len(queries)

    def check() -> None:
        if storage[0] != -1. or storage[-1] != -1.:
            raise RuntimeError("forecast wrote outside the output slice")
        if infer and any(not abs(p - q) <= 1e-12 for p, q in zip(inferred, weights[schedule], strict=True)):
            raise RuntimeError("inferred weights disagree with sequential goal inference")
        if any(abs(p - q) > 1e-12 or not 0 <= p <= 1 for p, q in zip(output, references[schedule], strict=True)):
            raise RuntimeError("move forecast disagrees with sequential goal mixture")

    return run, check


def watching() -> Callable[[], int]:
    """Filter observations on an installed stochastic model."""
    return _watching()


def changing_watching() -> Callable[[], int]:
    """Include packing a changing stream of observed moves."""
    return _watching(changing=True)


def labeled_watching() -> Callable[[], int]:
    """Alternate raw integer label streams, including native lookup and grouping."""
    return _watching(changing=True, labeled=True)


def encoded_watching() -> Callable[[], int]:
    """Alternate two streams of moves that arrive already encoded."""
    return _watching(changing=True, encoded=True)


def fresh_watching() -> Callable[[], int]:
    """Include callback discovery and valuation on each episode."""
    return _watching(install_each_time=True)


def finite_watching() -> Callable[[], int]:
    """Rebuild the full finite graph and valuation table in a static handler on each call."""
    return _watching(finite=True)


def reachable_watching() -> Callable[[], int]:
    """Discover reachable states anew from each stream of integer triples."""
    return _watching(reachable=True)


def _watching(*, finite: bool = False, reachable: bool = False, changing: bool = False, encoded: bool = False, labeled: bool = False,
              install_each_time: bool = False) -> Callable[[], int]:
    from nca.planner.wanting import NativeWatching

    watcher, moves, schedules = _watching_model()
    # Independent sequential Python filtering on each schedule.
    references = [
        (.07674336456638106, .08216986371312686, .05503140040304441, .025626681417602232,
         .009265133373631277, .005337703301104406, .004901104997544162, .015550875470418911,
         .05051211593336018, .1429923324832476, .3095296970844058, .22233972725613305),
        (.0004908875525761678, .0014982825182460367, .008378428488555802, .06076135485013153,
         .29116308364553206, .3760112536542567, .20234097218311156, .045981061626895414,
         .00872810929601295, .002159206500154447, .0010449791845140652, .001442380500013258),
    ]
    native_model = finite or reachable
    if native_model or install_each_time:
        schedule = 0
        if native_model:
            from nca import native

            kernel = native.load("goal_model")
            if kernel is None:
                raise RuntimeError("requires the native goal model benchmark")
            compiled = NativeWatching(dict.fromkeys(range(12), 1.), moves, kernel, sureness=.35, along=True,
                                      states=range(31) if finite else None)
            labels = [array("q", (item for event in stream for item in event)) for stream in schedules]
            output = array("d", [0.]) * len(references[0])

        def fresh() -> int:
            nonlocal schedule
            posterior: Iterable[float]
            if native_model:
                compiled.posterior_into(output, labels[schedule])
                posterior = output
            else:
                posterior = watcher.prepare(schedules[schedule]).posterior().values()
            if not all(abs(p - q) < 1e-11 for p, q in zip(posterior, references[schedule], strict=True)):
                raise RuntimeError("goal posterior disagrees with the sequential reference")
            schedule = 1 - schedule
            return len(schedules[0])

        return fresh
    installed = watcher.prepare(schedules[0])
    # Each schedule's first native posterior is checked against the sequential reference, and later
    # batches against it exactly.
    expected = []
    for observations, reference in zip(schedules, references, strict=True):
        expected.append(array("d", reference))
        installed.posterior_into(expected[-1], observations)
        if not all(abs(p - q) < 1e-11 for p, q in zip(expected[-1], reference, strict=True)):
            raise RuntimeError("goal posterior disagrees with the sequential reference")
    weights = array("d", expected[0])
    if labeled:
        labels = [array("q", (item for event in observations for item in event)) for observations in schedules]
        current = 0

        def native_labels() -> int:
            nonlocal current
            installed.posterior_labels_into(weights, labels[current])
            if weights != expected[current]:
                raise RuntimeError("integer label posterior disagrees with tuple input")
            current = 1 - current
            return len(schedules[0])

        return native_labels
    if encoded:
        requests = array("q")
        for observations in schedules:
            requests.extend(installed.encode(observations))
        stride = len(requests) // len(schedules)
        journal = memoryview(requests).toreadonly()
        streams = [journal[start:start + stride] for start in range(0, len(journal), stride)]
    else:
        streams = schedules
    batch = 0

    def run() -> int:
        nonlocal batch
        schedule = batch % 2 if changing else 0
        installed.posterior_into(weights, streams[schedule] if changing else None)
        if weights != expected[schedule]:
            raise RuntimeError("goal posterior changed between batches")
        batch += 1
        return len(schedules[schedule])

    return run


def choice() -> Callable[[], int]:
    """Alternate starting states in a single installed three-world model."""
    return _choice()


def fresh_choice() -> Callable[[], int]:
    """Include registration of transitions and valuations on every evaluation."""
    return _choice(install_each_time=True)


def _choice(*, install_each_time: bool = False) -> Callable[[], int]:
    from nca.planner.agency import ChoiceModel, Model

    def world(direction: int, slip: float) -> Model[int, int]:
        return lambda state, action: {(state + direction * action) % 37: 1 - slip,
                                      (state + direction * action + 1) % 37: slip}

    def value(goal: int, state: int) -> float:
        return -min((goal - state) % 37, (state - goal) % 37) / 37

    def install() -> ChoiceModel[int, int]:
        return ChoiceModel(range(37), (-2, -1, 0, 1, 3), dict.fromkeys(range(0, 37, 3), 1.), value,
                           alone=world(1, .125), among=world(1, .375), held=world(-1, .25), default=0)

    model = None if install_each_time else install()
    # Independent recursive reference for each starting state.
    references = ((3.6109179126442243, 0., -.0033783783783783786, -.413870884180972, -.39906993925116974,
                   -.24549557811390169), (3.6109179126442243, 0., -.0033783783783783786, -.40678552697167775,
                                         -.39040067808458473, -.26056383851627535))
    episode = 0

    def run() -> int:
        nonlocal episode
        choice = (model or install()).evaluate(13 * episode, 15)
        measures = (choice.count, choice.best, choice.reach, choice.understood, choice.free, choice.default)
        if not all(abs(x - y) < 1e-11 for x, y in zip(measures, references[episode], strict=True)):
            raise RuntimeError("meaningful choice disagrees with recursive reference")
        episode = 1 - episode
        return 15

    return run
