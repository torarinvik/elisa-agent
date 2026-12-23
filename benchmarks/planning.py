"""Depth-bounded search over a cyclic library with joins and callable slots."""

from __future__ import annotations

from array import array
from collections.abc import Callable, Iterable, Sequence
from typing import TYPE_CHECKING, Any
from dataclasses import dataclass
from itertools import pairwise

from nca.abi import Calls, Contract, Manifest, Module, Slot
from nca.optimize import GroundPlanner, _reference_min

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


def batched() -> Callable[[], int]:
    """Check all 32 target costs on every pass. Verify plan identities at setup."""
    return _batch(("t0",), frozenset(), 32)


def specialized() -> Callable[[], int]:
    """Resolve the parameter of every contract from a nested goal."""
    return _batch(("t0[pair[a,b]]",), frozenset(), 32, generic=True)


def constrained() -> Callable[[], int]:
    """Require both occurrences of t0 and the third position, t1."""
    return _batch(("t0", "t0", "t1"), frozenset({0, 1, 2}), 8)


def prices() -> Callable[[], int]:
    """Measure the constrained batch without retaining decisions."""
    return _batch(("t0", "t0", "t1"), frozenset({0, 1, 2}), 8, retain_plans=False)


def _batch(available: tuple[str, ...], required: frozenset[int], count: int,
           *, retain_plans: bool = True, generic: bool = False) -> Callable[[], int]:
    modules = library(generic=generic)
    goal = "t24[pair[a,b]]" if generic else "t24"
    lengths = array("q", range(1, count + 1))
    plans = GroundPlanner(modules, available, required=required, goals=(goal,),
                          specialization_fuel=12).solve(
        lengths, fuel=12, retain_plans=retain_plans)
    expected = array("d")
    for index, length in enumerate(lengths):
        reference = _reference_min(modules, available, goal, length, 12, required=required)
        if reference is None or plans.cost(index, goal) != reference[1]:
            raise RuntimeError("incorrect minimum cost")
        if retain_plans and plans.result(index, goal) != reference:
            raise RuntimeError("planning disagrees with the independent search")
        expected.append(reference[1])

    def run() -> int:
        plans.refresh(lengths)
        if plans.costs(goal) != expected:
            raise RuntimeError("incorrect minimum costs")
        return len(lengths)

    return run


def single() -> Callable[[], int]:
    """Include declaration packing and Python plan construction on every request."""
    from itertools import cycle

    from nca.optimize import plan_min

    modules = library()
    requests = []
    for length in range(1, 33):
        reference = _reference_min(modules, ("t0",), "t24", length, 12)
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


def pareto() -> Callable[[], int]:
    """Evaluate all cost/error tradeoffs and select under a fixed risk limit."""
    from nca.optimize import _reference_pareto, cheapest_within

    modules = library()
    errors = {m.manifest.ref: (1, 6, 2)[i % 3] / 128 for i, m in enumerate(modules)}
    lengths = array("q", range(1, 9))
    limit = .15
    batch = GroundPlanner(modules, ("t0",)).frontiers(
        lengths, "t24", errors, fuel=12, max_error=limit)
    expected = array("d")
    for index, length in enumerate(lengths):
        reference = _reference_pareto(modules, ("t0",), "t24", length, errors, fuel=12)
        if batch.result(index) != reference:
            raise RuntimeError("incorrect plan frontier")
        chosen = cheapest_within(reference, limit)
        expected.append(-1. if chosen is None else chosen.cost)

    def run() -> int:
        batch.refresh(lengths)
        if batch.prices() != expected:
            raise RuntimeError("incorrect risk-constrained prices")
        return len(lengths)

    return run


def _joins() -> list[Module]:
    modules: list[Module] = [
        Declaration(Manifest(str(i), "1", Contract(("x[?a]", "y[?a]"), f"z[t{i}]")))
        for i in range(8)]
    modules.append(Declaration(Manifest("finish", "1", Contract(("z[?b]",), "goal"))))
    return modules


def _paired_scopes() -> list[tuple[str, ...]]:
    """Eight scopes of the joins' inputs, each without one of the eight pairs."""
    return [tuple(f"{name}[t{i}]" for name in ("x", "y") for i in range(8) if i != skip)
            for skip in range(8)]


def binding_installation() -> Callable[[], int]:
    """Measure installation when the available scope changes between requests."""
    from itertools import cycle

    modules = _joins()
    scopes = _paired_scopes()
    requests = cycle(scopes)

    def install(available: tuple[str, ...]) -> GroundPlanner:
        return GroundPlanner(modules, available, goals=("goal",), specialization_fuel=3)

    for scope in scopes:
        result = install(scope).solve([1], fuel=3).result(0, "goal")
        if result is None or result != _reference_min(modules, scope, "goal", 1, 3):
            raise RuntimeError("incorrect free binding")

    def run() -> int:
        install(next(requests))
        return 1

    return run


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
    from nca.planner import PlannedRoutes, RouteRequests, plan
    from nca.planner.route_planner import RoutePlanner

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


def changing_inputs() -> Callable[[], int]:
    """The eight installation scopes streamed as masks over their union."""
    return _masked(tuple(255 ^ (1 << bit) for bit in range(8)))


def all_subsets() -> Callable[[], int]:
    """Every subset of eight input pairs, including no available pairs."""
    return _masked(tuple(range(256)))


def _masked(subsets: tuple[int, ...]) -> Callable[[], int]:
    modules = _joins()
    available = tuple(f"{name}[t{i}]" for name in ("x", "y") for i in range(8))
    planner = GroundPlanner(modules, available, goals=("goal",), specialization_fuel=3)
    lengths = array("q", [1]) * len(subsets)
    masks = bytearray()
    expected = array("d")
    for bits in subsets:
        row = bytes((bits >> (i % 8)) & 1 for i in range(len(available)))
        masks.extend(row)
        scope = tuple(t for t, enabled in zip(available, row, strict=True) if enabled)
        result = _reference_min(modules, scope, "goal", 1, 3)
        expected.append(-1. if result is None else result[1])

    def run() -> int:
        if planner.scoped_prices(masks, lengths, "goal", fuel=3) != expected:
            raise RuntimeError("incorrect prices for changing inputs")
        return len(lengths)

    return run


def stream_eight() -> Callable[[], int]:
    return _scope_stream(8, False)


def bound_eight() -> Callable[[], int]:
    return _scope_stream(8, True)


def stream_subsets() -> Callable[[], int]:
    return _scope_stream(256, False)


def bound_subsets() -> Callable[[], int]:
    return _scope_stream(256, True)


def _scope_stream(rows: int, bind: bool) -> Callable[[], int]:
    """Alternate paired and disjoint inputs, copying each incoming frame and exporting every price."""
    from itertools import cycle

    available = tuple(f"{name}[t{i}]" for name in ("x", "y") for i in range(8))
    planner = GroundPlanner(_joins(), available, goals=("goal",), specialization_fuel=3)
    subsets = tuple(range(256)) if rows == 256 else tuple(255 ^ (1 << i) for i in range(8))
    frames = cycle((
        (bytes((bits >> (i % 8)) & 1 for bits in subsets for i in range(16)),
         array("d", (2. if bits else -1. for bits in subsets)).tobytes()),
        (bytes(((bits >> (i % 8)) & 1) ^ (i // 8) for bits in subsets for i in range(16)),
         (array("d", [-1.]) * rows).tobytes()),
    ))
    masks = memoryview(bytearray(rows * len(available)))
    lengths = array("q", [1]) * rows
    query = (planner.bind_scoped_prices(masks, lengths, "goal", fuel=3) if bind else
             lambda: planner.scoped_prices(masks, lengths, "goal", fuel=3))

    def run() -> int:
        incoming, expected = next(frames)
        masks[:] = incoming
        if query().tobytes() != expected:
            raise RuntimeError("incorrect streamed prices")
        return rows

    return run


def independent_inputs() -> Callable[[], int]:
    """Price every independent subset of the sixteen inputs as byte masks."""
    return _independent_inputs(False)


def packed_inputs() -> Callable[[], int]:
    """The same independent scopes with one bit per installed input."""
    return _independent_inputs(True)


def _independent_inputs(packed: bool) -> Callable[[], int]:
    available = tuple(f"{name}[t{i}]" for name in ("x", "y") for i in range(8))
    planner = GroundPlanner(_joins(), available, goals=("goal",), specialization_fuel=3)
    rows = range(1 << len(available))
    lengths = array("q", [1]) * len(rows)
    masks = (b"".join(bits.to_bytes(2, "little") for bits in rows) if packed else
             bytes((bits >> i) & 1 for bits in rows for i in range(len(available))))
    # Exactly one join and one finish are necessary and sufficient for any matched pair.
    expected = array("d", (2. if bits & (bits >> 8) else -1. for bits in rows)).tobytes()

    def run() -> int:
        prices = planner.scoped_prices(masks, lengths, "goal", fuel=3, packed=packed)
        if prices.tobytes() != expected:
            raise RuntimeError("incorrect prices for independent inputs")
        return len(lengths)

    return run


def _competitors() -> list[Module]:
    rules: list[tuple[tuple[str, ...], str, float]] = [(("x[?a]",), "goal", 1.)]
    rules.extend((("source",), f"x[t{i}]", 0.) for i in range(32))
    rules.extend(((), f"x[t{i}]", 1.) for i in reversed(range(32)))
    rules.append(((), "source", 1.))
    return [Declaration(Manifest(str(i), "1", Contract(args, out), cost))
            for i, (args, out, cost) in enumerate(rules)]


def competing() -> Callable[[], int]:
    """Inspect the tied winner at alternating depths over one installed graph."""
    from itertools import cycle

    modules = _competitors()
    planner = GroundPlanner(modules, (), goals=("goal",), specialization_fuel=3)
    requests = cycle([(fuel, _reference_min(modules, (), "goal", 1, fuel)) for fuel in (2, 3)])
    lengths = array("q", [1])

    def run() -> int:
        fuel, expected = next(requests)
        if expected is None or planner.solve(lengths, fuel=fuel).result(0, "goal") != expected:
            raise RuntimeError("wrong depth-dependent winner")
        return 1

    return run


def competing_batch() -> tuple[Callable[[], int], Callable[[], None]]:
    """Retain minimum-cost decisions at both depths and check every tied winner."""
    modules = _competitors()
    planner = GroundPlanner(modules, (), goals=("goal",), specialization_fuel=3)
    lengths = array("q", range(1, 33))
    batches = [(planner.solve(lengths, fuel=fuel),
                [_reference_min(modules, (), "goal", length, fuel) for length in lengths])
               for fuel in (2, 3)]

    def run() -> int:
        for plans, _ in batches:
            plans.refresh(lengths)
        return len(lengths) * len(batches)

    def check() -> None:
        for plans, expected in batches:
            for index, winner in enumerate(expected):
                if winner is None or plans.result(index, "goal") != winner:
                    raise RuntimeError("wrong depth-dependent minimum-cost winner")

    return run, check


def changing_risk() -> Callable[[], int]:
    """Replay packed, length-specific error bounds on a fixed cyclic library."""
    return _changing_risk(pack=False)


def mapped_risk() -> Callable[[], int]:
    """Include conversion of per-request mappings into packed rate rows."""
    return _changing_risk(pack=True)


def _changing_risk(*, pack: bool) -> Callable[[], int]:
    from nca.optimize import _reference_pareto, cheapest_within

    modules = library()
    planner = GroundPlanner(modules, ("t0",))
    lengths = array("q", range(1, 17))
    mappings = []
    expected = array("d")
    for length in lengths:
        rates = {m.manifest.ref: (i + length) % 5 / 128 for i, m in enumerate(modules)}
        mappings.append(rates)
        reference = _reference_pareto(modules, ("t0",), "t24", length, rates, fuel=12)
        chosen = cheapest_within(reference, .15)
        expected.append(-1. if chosen is None else chosen.cost)

    def prepare() -> array[float]:
        return planner.pack_risk_rates(mappings)

    rows = prepare()
    batch = planner.risk_prices(lengths, "t24", rows, fuel=12, max_error=.15)

    def run() -> int:
        batch.refresh(lengths, prepare() if pack else rows)
        if batch.prices() != expected:
            raise RuntimeError("incorrect length-dependent risk prices")
        return len(lengths)

    return run


def route_charges() -> Callable[[], int]:
    """Charge shared applications through maps and higher-order calls."""
    from nca.evidence import RiskProgram, rates, route_risk
    from nca.planner import Apply, Given, Map, Plan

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


def package_risk() -> Callable[[], int]:
    """Charge a composite's internal map and feed the entire table to search."""
    from nca.evidence import RiskProgram, rates
    from nca.objects import Composite
    from nca.optimize import _reference_pareto, cheapest_within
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
    expected = array("d")
    for length in lengths:
        reference = _reference_pareto(modules, ("t0",), "t24", length, rates(bounds, length), fuel=12)
        chosen = cheapest_within(reference, .0625)
        expected.append(-1. if chosen is None else chosen.cost)
    if len(set(expected)) < 2:
        raise RuntimeError("expected a length-dependent choice")
    planner = GroundPlanner(modules, ("t0",))
    program = RiskProgram.for_modules(planner.risk_modules)
    packed = program.pack(bounds)
    rows = program.evaluate(lengths, packed)
    batch = planner.risk_prices(lengths, "t24", rows, fuel=12, max_error=.0625)

    def run() -> int:
        program.evaluate(lengths, packed, out=rows)
        batch.refresh(lengths, rows)
        if batch.prices() != expected:
            raise RuntimeError("incorrect package risk prices")
        return len(lengths)

    return run


def shallow_depths() -> Callable[[], int]:
    """Find first feasible depths under every subset of eight available types."""
    return _reachability(False)


def stable_prefixes() -> Callable[[], int]:
    """Check prefix lengths against direct search in seeded declaration order."""
    return _reachability(True, shuffle=True)


def ordered_prefixes() -> Callable[[], int]:
    """The same scopes with the original library order."""
    return _reachability(True)


def _reachability(stable: bool, *, shuffle: bool = False) -> Callable[[], int]:
    from random import Random

    from nca.index import ProducerIndex
    from nca.planner import _plan

    modules = library()
    available = tuple(f"t{i}" for i in range(8))
    if shuffle:
        Random(37).shuffle(modules)
    planner = GroundPlanner(modules, available)
    masks = bytearray()
    expected = array("q")
    for bits in range(256):
        row = bytes((bits >> i) & 1 for i in range(8))
        masks.extend(row)
        scope = tuple(t for t, enabled in zip(available, row, strict=True) if enabled)
        index = ProducerIndex(modules)
        if stable:
            expected.append(next((k for k in range(index.size + 1)
                                  if _plan(index, k, scope, "t24", 12) is not None), -1))
        else:
            expected.append(next((d for d in range(1, 13)
                                  if _plan(index, index.size, scope, "t24", d) is not None), 0))
    query = planner.scoped_prefixes if stable else planner.scoped_depths

    def run() -> int:
        if query(masks, "t24", fuel=12) != expected:
            raise RuntimeError("incorrect first feasible prefix or depth")
        return len(expected)

    return run


def repeated_arguments() -> Callable[[], int]:
    """Inspect both witnesses for every subset of three positional inputs."""
    return _argument_requests(False)


def packed_arguments() -> Callable[[], int]:
    """The same requests with a single crossing and packed witness comparison."""
    return _argument_requests(True)


def _argument_requests(packed: bool) -> Callable[[], int]:
    from nca.index import ProducerIndex
    from nca.planner import _shallow
    from nca.planner.witnesses import WitnessBatch

    modules = [Declaration(Manifest("combine", "1", Contract(("a", "a", "b"), "c")))]
    available = ("a", "a", "b")
    requests = []
    for mask in range(8):
        required = frozenset(i for i in range(3) if mask >> i & 1)
        graph = GroundPlanner(modules, available, required=required)
        expected = _shallow(ProducerIndex(modules), 1, available, "c", 4, required)
        if expected is None or graph.shallow("c", fuel=4) != expected:
            raise RuntimeError("unexpected position order")
        requests.append((graph, expected))

    if packed:
        batch = WitnessBatch([graph for graph, _ in requests])
        queries = batch.pack((i, "c", 4, stable) for i in range(8) for stable in (False, True))
        batch.refresh(queries)
        for index, (_, route) in enumerate(requests):
            if (batch.result(2 * index) != (None, 2, route)
                    or batch.result(2 * index + 1) != (1, 2, route)):
                raise RuntimeError("incorrect packed witness")
        reference = batch.snapshot()

        def refresh() -> int:
            batch.refresh(queries)
            if batch.snapshot() != reference:
                raise RuntimeError("packed witnesses changed")
            return 2 * len(requests)

        return refresh

    def run() -> int:
        for planner, route in requests:
            if (planner.shallow("c", fuel=4) != route
                    or planner.stable("c", fuel=4) != (1, 2, route)):
                raise RuntimeError("unexpected positional witness")
        return 2 * len(requests)

    return run


def route_catalog() -> Callable[[], int]:
    """Repack all requests, then compare the whole catalog."""
    return _cyclic_catalog(False)


def installed_catalog() -> Callable[[], int]:
    """Reuse query identities and pass the depth bound at dispatch."""
    return _cyclic_catalog(True)


def competing_catalog() -> Callable[[], int]:
    """Inspect both policies for all targets as producer eligibility changes."""
    modules = _competitors()
    goals = tuple(dict.fromkeys(m.manifest.contract.output for m in modules))
    return _catalog(modules, (), goals, (2, 3), installed=True)


def forward_catalog() -> Callable[[], int]:
    """Combine recursively generated outputs with a free input pattern."""
    modules: list[Module] = [
        Declaration(Manifest("wrap", "1", Contract(("?x",), "wrap[?x]"))),
        Declaration(Manifest("drop", "1", Contract(("wrap[?x]",), "goal"))),
    ]
    available = tuple(f"t{i}" for i in range(32))
    goals = tuple(f"wrap[{t}]" for t in available) + ("goal", "missing")
    return _catalog(modules, available, goals, (4, 8), installed=True)


def late_sources() -> Callable[[], int]:
    """Expose sequence values exactly at the catalog's maximum depth."""
    modules: list[Module] = [
        Declaration(Manifest("project", "1", Contract(("wrap[?x]",), "?x"))),
    ]
    targets = tuple(f"seq[t{i}]" for i in range(32))
    available = tuple("wrap[" * 3 + t + "]" * 3 for t in targets)
    return _catalog(modules, available, targets + ("seq[missing]",), (3, 4), installed=True)


def nested_sources() -> Callable[[], int]:
    """Alternate a depth-four hit and miss through two nested map scopes."""
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        raise RuntimeError("native planner required")
    # Constructors 0 and 1 denote sequences and wrappers. The only
    # declaration removes a wrapper, so both sequence levels must map.
    arities = array("q", [1, 1] + [0] * 17)
    program = array("q", [-1, 1, -1])
    ends = array("q", [3])
    requests = [(array("q", (token for i in root for token in (0, 0, 1, i))),
                 array("q", [0, 0, goal])) for root, goal in _nested_catalog()]
    scratch = tuple(array("q", [0]) * 4096 for _ in range(3))
    index = 0

    def run() -> int:
        nonlocal index
        available, goals = requests[index]
        result = kernel.coverage(arities, program, ends, available, goals, 4, 0, *scratch)
        if result["reached"] != (4 if index % 2 == 0 else 0):
            raise RuntimeError("nested reachability disagrees with the source catalog")
        index = (index + 1) % len(requests)
        return 1

    return run


def _nested_catalog() -> list[tuple[list[int], int]]:
    return [([i for i in range(2, 19) if i != omitted], 18 if omitted % 2 == 0 else omitted)
            for omitted in range(2, 18)]


def nested_batch() -> Callable[[], int]:
    """Run the same independent nested requests together."""
    from nca.planner.specialize import CoverageBatch

    project = Declaration(Manifest("project", "1", Contract(("box[?x]",), "?x")))
    requests = [([f"seq[seq[box[t{i}]]]" for i in root], [f"seq[seq[t{goal}]]"], 4)
                for root, goal in _nested_catalog()]
    batch = CoverageBatch([project], requests)
    expected = array("q", [4, 1, 0, 0] * (len(requests) // 2))

    def run() -> int:
        if batch.run() != expected:
            raise RuntimeError("nested batch disagrees with the source catalog")
        return len(requests)

    return run


def source_batch() -> Callable[[], int]:
    """Plan the 32 changing-source requests together and compare every packed tree."""
    from nca.planner import Apply, Given, Map, MapBatch

    project = Declaration(Manifest("project", "1", Contract(("box[?x]",), "?x")))
    convert = Declaration(Manifest("convert", "1", Contract(("?x",), "pair[?x,?x]")))
    requests = []
    expected = []
    for index in range(32):
        element = f"t{index}"
        source = f"seq[{element}]"
        wrapped = f"box[{source}]"
        requests.append((("seq[other]", wrapped), f"seq[pair[{element},{element}]]", 3))
        expected.append(Map(element, Apply(convert, (Given(element),), binding=(("x", element),)),
                            Apply(project, (Given(wrapped),), binding=(("x", source),))))
    batch = MapBatch([project, convert], requests)
    reference = batch.run().tobytes()
    if any(batch.result(i) != tree for i, tree in enumerate(expected)):
        raise RuntimeError("incorrect polymorphic batch result")

    def run() -> int:
        if batch.run().tobytes() != reference:
            raise RuntimeError("changed packed map witnesses")
        return len(requests)

    return run


def _scoped_source_workload() -> tuple[list[Module], list[tuple[tuple[str, ...], str, int]]]:
    modules: list[Module] = [
        Declaration(Manifest("wrap", "1", Contract(("?x",), "box[?x]"))),
        Declaration(Manifest("project", "1", Contract(("box[?x]",), "?x"))),
    ]
    requests: list[tuple[tuple[str, ...], str, int]] = []
    for index in range(16):
        source, target = f"s{index}", f"t{index}"
        modules.append(Declaration(Manifest(f"convert-{index}", "1", Contract((source,), f"box[{target}]"))))
        requests.extend([((f"box[seq[{source}]]",), f"seq[{target}]", depth) for depth in (3, 4)])
    return modules, requests


def scoped_source_batch() -> Callable[[], int]:
    """Check witnesses with competing open source productions and bounded misses."""
    from nca.index import ProducerIndex
    from nca.planner import MapBatch, _shallow

    modules, requests = _scoped_source_workload()
    producer_index = ProducerIndex(modules)
    expected = [_shallow(producer_index, producer_index.size, root, goal, depth) for root, goal, depth in requests]
    if any((route is not None) != bool(i % 2) for i, route in enumerate(expected)):
        raise RuntimeError("scoped source control does not have the expected reachability")
    batch = MapBatch(modules, requests)
    reference = batch.run().tobytes()
    if any(batch.result(i) != route for i, route in enumerate(expected)):
        raise RuntimeError("scoped source witnesses differ from recursive search")

    def run() -> int:
        if batch.run().tobytes() != reference:
            raise RuntimeError("changed packed scoped witnesses")
        return len(requests)

    return run


def indexed_source_batch() -> Callable[[], int]:
    """Accept changing typed request buffers and check the packed witnesses."""
    from nca.index import ProducerIndex
    from nca.planner import MapPlanner, _shallow

    modules, requests = _scoped_source_workload()
    registered = tuple(t for root, goal, _ in requests for t in (*root, goal))
    planner = MapPlanner(modules, registered)
    producer_index = ProducerIndex(modules)
    scenarios: list[tuple[array[int], array[int], bytes]] = []
    for group in (requests, requests[8:] + requests[:8]):
        givens = array("q", (planner.type_handle(root[0]) for root, _, _ in group))
        goals = array("q", (planner.type_handle(goal) for _, goal, _ in group))
        bounds = array("q", (value for row, (_, goal, depth) in enumerate(group)
                             for value in (row + 1, planner.type_handle(goal), depth)))
        reference = planner.run(givens, bounds).tobytes()
        expected = [_shallow(producer_index, producer_index.size, root, goal, depth)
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


def batched_arguments() -> tuple[Callable[[], int], Callable[[], None]]:
    """Positional witnesses for every satisfiable requirement in eight independent type families, in one crossing."""
    from nca.index import ProducerIndex
    from nca.planner import _shallow
    from nca.planner.witnesses import WitnessBatch

    graphs, routes = [], []
    for family in range(8):
        a, b, c = f"a{family}", f"b{family}", f"c{family}"
        modules = [Declaration(Manifest(f"combine{family}", "1", Contract((a, a, b), c)))]
        index = ProducerIndex(modules)
        available = (a,) * 4 + (b,) * 4
        for mask in range(1 << len(available)):
            required = frozenset(i for i in range(len(available)) if mask >> i & 1)
            expected = _shallow(index, 1, available, c, 4, required)
            if expected is None:
                continue
            graph = GroundPlanner(modules, available, required=required)
            if graph.shallow(c, fuel=4) != expected:
                raise RuntimeError("unexpected position order")
            graphs.append((graph, c))
            routes.append(expected)
    batch = WitnessBatch([graph for graph, _ in graphs])
    queries = batch.pack((i, goal, 4, stable) for i, (_, goal) in enumerate(graphs) for stable in (False, True))
    batch.refresh(queries)
    for position, route in enumerate(routes):
        if batch.result(2 * position) != (None, 2, route) or batch.result(2 * position + 1) != (1, 2, route):
            raise RuntimeError("incorrect packed witness")
    reference = batch.snapshot()

    def run() -> int:
        batch.refresh(queries)
        return 2 * len(graphs)

    def check() -> None:
        if batch.snapshot() != reference:
            raise RuntimeError("packed witnesses changed")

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


def first_maps() -> Callable[[], int]:
    """Alternate the last source-only depth and the first reachable map layer."""
    modules: list[Module] = [
        Declaration(Manifest("project", "1", Contract(("wrap[?x]",), "?x"))),
    ]
    targets = tuple(f"t{i}" for i in range(32))
    modules.extend(Declaration(Manifest(t, "1", Contract(("a",), t))) for t in targets)
    goals = tuple(f"seq[{t}]" for t in targets) + ("seq[missing]",)
    return _catalog(modules, ("wrap[seq[a]]",), goals, (2, 3), installed=True)


def _cyclic_catalog(installed: bool) -> Callable[[], int]:
    goals = tuple(f"t{i}" for i in range(32))
    return _catalog(library(), ("t0",), goals, (12,), installed=installed)


def _catalog(modules: list[Module], available: tuple[str, ...], goals: tuple[str, ...],
             depths: tuple[int, ...], *, installed: bool) -> Callable[[], int]:
    from itertools import cycle

    from nca.index import ProducerIndex
    from nca.planner import _plan
    from nca.planner.witnesses import WitnessBatch

    planner = GroundPlanner(modules, available, goals=goals, specialization_fuel=max(depths))
    batch = WitnessBatch([planner], result_bytes=1024 * 1024)
    queries = [(0, goal, max(depths), stable) for goal in goals for stable in (False, True)]
    registered = batch.pack(queries)
    index = ProducerIndex(modules)
    references = {}
    for fuel in depths:
        batch.refresh(registered, fuel=fuel)
        for i, (_, target, _, stable) in enumerate(queries):
            prefixes = range(index.size + 1) if stable else (index.size,)
            expected = next(((k if stable else None, d, route) for k in prefixes
                             for d in range(1, fuel + 1)
                             if (route := _plan(index, k, available, target, d)) is not None), None)
            if batch.result(i) != expected:
                raise RuntimeError("route catalog disagrees with prefix search")
        references[fuel] = batch.snapshot()
    requests = cycle(references.items())

    def run() -> int:
        fuel, reference = next(requests)
        if installed:
            batch.refresh(registered, fuel=fuel)
        else:
            batch.refresh(batch.pack(queries))
        if batch.snapshot() != reference:
            raise RuntimeError("route catalog changed")
        return len(queries)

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
