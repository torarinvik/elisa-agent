"""Planning with polymorphic contracts (THEORY §2), its pruning oracles
(THEORY §12), and eliminators (THEORY §20.7)."""

import itertools
from dataclasses import dataclass, field
from typing import Any, Callable

import numpy as np
import pytest

from nca import native
from nca.abi import (App, Calls, Contract, Manifest, Message, ScopedName, Term, Var, VarName,
                     format_type, parse_type, type_variables)
from nca.index import ProducerIndex
from nca.optimize import plan_min, plan_pareto
from nca.planner import Apply, Given, Map, Plan, _shallow, plan, plan_stable
from nca.planner.route_planner import RoutePlanner
from nca.planner.specialize import UnsupportedContract
from nca.router import infer
from nca.runtime import execute
from nca.workspace import Workspace

TEXT = "text.v1"
INT = "int.v1"


@dataclass
class Fn:
    manifest: Manifest
    fn: Callable[..., Any] = field(repr=False)

    def invoke(self, *inputs: Any) -> Any:
        return self.fn(*inputs)


def fn(module_id: str, inputs: list[str], output: str, f: Callable[..., Any]) -> Fn:
    return Fn(Manifest(module_id, "1.0.0", Contract(tuple(inputs), output)), f)


def test_polymorphic_contracts_are_instantiated_by_the_goal() -> None:
    """A generic module is planned at the instance its goal selects, checked,
    and executed with the instance's types."""
    dup = fn("dup", ["?a"], "pair[?a,?a]", lambda x: (x, x))
    swap = fn("swap", ["pair[?a,?b]"], "pair[?b,?a]", lambda p: (p[1], p[0]))
    tag = fn("tag", [INT], "pair[int.v1,text.v1]", lambda x: (x, str(x)))
    modules = [dup, swap, tag]
    route = plan(modules, (INT,), "pair[text.v1,int.v1]")
    assert isinstance(route, Apply) and route.module is swap
    assert route.binding == (("a", INT), ("b", TEXT))
    assert infer(modules, (INT,), route) == "pair[text.v1,int.v1]"
    assert infer(modules, (INT,), Apply(swap, route.args, (), (("a", TEXT), ("b", INT)))) is None
    assert infer(modules, (INT,), Apply(swap, route.args, (), (("a", INT),))) is None
    workspace = Workspace()
    message = Message(INT, 7, "input")
    workspace.post(message)
    result = execute(route, {INT: message}, workspace, budget=10)
    assert (result.type_id, result.payload) == ("pair[text.v1,int.v1]", ("7", 7))
    doubled = plan(modules, (TEXT,), "pair[text.v1,text.v1]")
    assert isinstance(doubled, Apply) and doubled.module is dup
    assert plan(modules, (TEXT,), "pair[text.v1,int.v1]") is None
    assert plan_stable(modules, (INT,), "pair[text.v1,int.v1]") == route
    cheapest = plan_min(modules, (INT,), "pair[text.v1,int.v1]", length=1)
    assert cheapest is not None and cheapest[0] == Apply(
        swap, (Apply(tag, (Given(INT),)),), (), (("a", INT), ("b", TEXT)))


def _ground_terms(depth: int) -> list[str]:
    terms = ["c0.v1", "c1.v1", "c2.v1"]
    for _ in range(depth):
        terms = sorted({*terms, *(f"box[{t}]" for t in terms),
                        *(f"pair[{a},{b}]" for a in terms for b in terms)})
    return terms


def test_polymorphic_planning_equals_planning_with_instances() -> None:
    """Planning with range-restricted contracts returns exactly the plan found
    over their instances, each placed at its contract's position (Theorem 2.4:
    a goal selects at most one instance per contract). With fuel 3, goals of
    depth at most 2 and inputs of depth at most 1, every instance a plan can
    use binds one variable to a term of depth at most 2, or two variables to
    terms of depth at most 1."""
    rng = np.random.default_rng(1)
    universe, wide = _ground_terms(1), _ground_terms(2)
    generic = [("dup", ["?a"], "pair[?a,?a]"), ("swap", ["pair[?a,?b]"], "pair[?b,?a]"),
               ("box", ["?a"], "box[?a]"), ("unbox", ["box[?a]", "c0.v1"], "?a")]
    for trial in range(40):
        specs = [(f"m{k}", [str(rng.choice(universe))], str(rng.choice(universe)))
                 for k in range(int(rng.integers(2, 6)))]
        specs += [generic[i] for i in rng.permutation(len(generic))[:int(rng.integers(1, 5))]]
        order = rng.permutation(len(specs))
        modules = [fn(f"{specs[i][0]}-{trial}", specs[i][1], specs[i][2], lambda *x: x)
                   for i in order]
        instances: list[Fn] = []
        origin: dict[int, tuple[str, tuple[tuple[VarName, str], ...]]] = {}
        for module in modules:
            contract = module.manifest.contract
            names = sorted(type_variables(parse_type(contract.output)))
            for values in itertools.product(wide if len(names) == 1 else universe,
                                            repeat=len(names)):
                binding = tuple(zip(names, values))
                copy = Fn(Manifest(module.manifest.module_id, "1.0.0",
                                   contract.instance(binding)), module.fn)
                instances.append(copy)
                origin[id(copy)] = (module.manifest.module_id, binding)

        def shape(node: Plan, generic_plan: bool) -> Any:
            if isinstance(node, Given):
                return node.type_id
            if isinstance(node, Map):
                return ("map", node.element, shape(node.body, generic_plan),
                        shape(node.source, generic_plan))
            key = ((node.module.manifest.module_id, node.binding) if generic_plan
                   else origin[id(node.module)])
            return (key, tuple(shape(a, generic_plan) for a in node.args))

        available = (str(rng.choice(universe)), "c0.v1")
        near = [f"box[{available[0]}]", f"pair[{available[0]},{available[0]}]",
                f"pair[c0.v1,{available[0]}]", f"box[box[{available[0]}]]"]
        for goal in [*rng.choice(wide, size=30), *near]:
            found = plan(modules, available, str(goal), fuel=3)
            expected = plan(instances, available, str(goal), fuel=3)
            assert (found is None) == (expected is None)
            if found is not None and expected is not None:
                assert shape(found, True) == shape(expected, False)
                assert infer(modules, available, found) == goal


def test_mixed_contract_duplicate_givens_keep_first_occurrence() -> None:
    consume = fn("consume", ["box[?a]", "?a"], INT, len)
    empty = fn("empty", [], "box[?b]", list)
    # Matching either input alone is possible, but they require different a.
    other = fn("other", ["?a", "box[?a]"], "other[?a]", list)
    modules = [consume, empty, other]
    available = ("box[x]", TEXT, "box[x]", TEXT)
    expected = _shallow(ProducerIndex(modules), len(modules), available, INT, 3)
    assert isinstance(expected, Apply)
    assert expected.args[1] == Given("box[x]")
    assert plan(modules, available, INT, 3) == expected
    assert plan([consume, empty], (), INT, 3) is None


@pytest.mark.skipif(native.load("planner") is None, reason="requires the native planner")
def test_requests_the_native_planner_refuses_use_the_reference_search() -> None:
    same = fn("same", ["?a"], "box[?a]", list)
    with pytest.warns(RuntimeWarning, match="Python search .open request types"):
        assert plan([same], ("?x",), "?x") == Given("?x")
    with pytest.warns(RuntimeWarning, match="Python search .malformed request types"):
        assert plan([same], ("pair[a, b]",), "pair[a, b]") == Given("pair[a, b]")
    for inputs in (("a b",), ("",), ("a", ""), ("a b", ""), ("", "a"), ("a -> c",), ("(a -> c)",)):
        with pytest.raises(UnsupportedContract, match="malformed request types"):
            RoutePlanner.available([same]).shallow(inputs, "c", 3, frozenset())


def test_pattern_search_reuses_buffers_and_rolls_back_failed_equations() -> None:
    from nca.planner.specialize import PatternSearch

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires native planning")
    consume = fn("consume", ["pair[?a,?a]", "box[?a]"], INT, len)
    cyclic = fn("cycle", [], "pair[?x,box[?x]]", list)
    generic = fn("generic", [], "pair[?b,?b]", list)
    wrong = fn("wrong", [], "pair[x,y]", list)
    last = fn("last", [TEXT], "box[box[x]]", list)
    modules = [consume, cyclic, wrong, generic, last]
    search = PatternSearch(kernel, modules, (TEXT,), INT)
    assert not search.run(2)
    assert search.result(0) is None
    expected = _shallow(ProducerIndex(modules), len(modules), (TEXT,), INT, 3)
    assert isinstance(expected, Apply) and expected.binding == (("a", "box[x]"),)
    assert search.run(3)
    assert search.result(0) == expected
    assert not search.run(2)
    with pytest.raises(MemoryError, match="decision budget"):
        PatternSearch(kernel, modules, (TEXT,), INT, decision_cells=1).run(3)
    with pytest.raises(MemoryError, match="workspace"):
        PatternSearch(kernel, modules, (TEXT,), INT, workspace_bytes=64).run(3)
    with pytest.raises(UnsupportedContract, match="scoped map"):
        PatternSearch(kernel, [], ("seq[x]",), "seq[y]").run(2)


def test_pattern_search_validates_even_unvisited_declarations() -> None:
    from array import array

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires native planning")
    # The first given already solves the goal. A truncated constructor,
    # skipped variable number or open given must still invalidate the program.
    for program, ends, givens in [([0, 1], [1, 2], 1), ([0, -2], [1, 2], 1),
                                  ([0, -1], [1, 2], 2), ([0, 0], [2], 1)]:
        result = array("q", [19]) * 8
        with pytest.raises(kernel.PlanningError) as failure:
            kernel.pattern_plan([0, 1], program, ends, givens, [0], 1, 3, 20,
                                array("q", [0]) * 8, array("q", [0]) * 8,
                                array("q", [0]) * 9, result)
        assert failure.value.code == 1
        assert list(result) == [19] * 8


@pytest.mark.parametrize("available", [(TEXT,), (TEXT, TEXT)])
def test_mixed_patterns_match_reference_in_installation_order(available: tuple[str, ...]) -> None:
    from nca.planner.specialize import PatternSearch

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires native planning")
    rng = np.random.default_rng(253)
    consume = fn("consume", ["box[?a]", "box[?a]"], INT, len)
    empty = fn("empty", [], "box[?a]", list)
    producers = [fn("left", [TEXT], "box[x]", list), fn("right", [], "box[y]", list),
                 fn("wrap", ["?x"], "box[?x]", list), fn("pair", [], "box[pair[x,y]]", list)]
    for _ in range(64):
        modules = [consume, empty, *[p for p in producers if rng.integers(2)]]
        rng.shuffle(modules)
        search = PatternSearch(kernel, modules, available, INT)
        for depth in (1, 2, 3):
            expected = _shallow(ProducerIndex(modules), len(modules), available, INT, depth)
            search.run(depth)
            assert search.result(0) == expected


@pytest.mark.filterwarnings("error:plan is using Python search")
def test_free_variables_are_determined_by_the_inputs() -> None:
    """A contract whose input variables the goal leaves open is planned through
    pattern goals: its inputs' plans determine them (THEORY §2.2)."""
    length = fn("length", ["seq[?a]"], INT, len)
    nothing = fn("nothing", [], "seq[?a]", list)
    split = fn("split", [TEXT], "seq[text.v1]", str.split)
    route = plan([length, nothing, split], (TEXT,), INT)
    assert isinstance(route, Apply) and route.binding == (("a", TEXT),)
    assert route.args == (Apply(split, (Given(TEXT),)),)
    assert infer([length, nothing, split], (TEXT,), route) == INT
    assert infer([length, nothing, split], (TEXT,), Apply(length, route.args)) is None
    workspace = Workspace()
    message = Message(TEXT, "a b c", "input")
    workspace.post(message)
    assert execute(route, {TEXT: message}, workspace, budget=10).payload == 3
    assert plan([length, nothing], (TEXT,), INT) is None
    pairs = fn("pairs", ["seq[?a]", "seq[?a]"], INT, lambda a, b: len(a) + len(b))
    both = plan([pairs, nothing, split], (TEXT,), INT)
    assert isinstance(both, Apply) and both.binding == (("a", TEXT),)
    assert both.args == (Apply(nothing, (), (), (("a", TEXT),)), Apply(split, (Given(TEXT),)))


def test_free_variable_planning_is_sound_and_complete_against_instances() -> None:
    """Pattern search plans a goal exactly when the library of instances does,
    and every plan it returns is well-typed (Theorem 2.5). Within fuel 3 from
    inputs of depth at most 1, every type a plan can produce or bind has depth
    at most 2, so one-variable instances over those terms suffice. Every
    variable occurs in an input, so no candidate is ambiguous and the
    instances are an exact reference."""
    rng = np.random.default_rng(2)
    universe, wide = _ground_terms(1), _ground_terms(2)
    generic = [("forget", ["box[?a]"], "c1.v1"), ("size", ["box[?a]", "c0.v1"], "c2.v1"),
               ("box", ["?a"], "box[?a]"),
               ("unbox", ["box[?a]"], "?a"), ("dup", ["?a"], "pair[?a,?a]")]
    planned = through_free = 0

    def free_used(node: Plan) -> bool:
        if isinstance(node, Given):
            return False
        if isinstance(node, Map):
            return free_used(node.body) or free_used(node.source)
        return bool(node.module.manifest.contract.free) or any(free_used(a) for a in node.args)

    for trial in range(80):
        specs = [(f"m{k}", [str(rng.choice(universe))], str(rng.choice(universe)))
                 for k in range(int(rng.integers(1, 4)))]
        specs += [generic[i] for i in rng.permutation(len(generic))[:int(rng.integers(1, 5))]]
        modules = [fn(f"{specs[i][0]}-{trial}", specs[i][1], specs[i][2], lambda *x: x)
                   for i in rng.permutation(len(specs))]
        instances = [Fn(Manifest(m.manifest.module_id, "1.0.0",
                                 m.manifest.contract.instance(((name, t),))), m.fn)
                     if m.manifest.contract.variables else m
                     for m in modules
                     for name in sorted(m.manifest.contract.variables) or [""]
                     for t in (wide if m.manifest.contract.variables else [""])]
        available = (str(rng.choice(universe)), "c0.v1")
        goals = [*rng.choice(wide, size=20), "c1.v1", "c2.v1", f"box[{available[0]}]"]
        for goal in goals:
            found = plan(modules, available, str(goal), fuel=3)
            expected = plan(instances, available, str(goal), fuel=3)
            assert (found is None) == (expected is None), (goal, specs)
            if found is not None:
                planned += 1
                through_free += free_used(found)
                assert infer(modules, available, found) == goal
    assert planned > 100 and through_free > 30


@pytest.mark.parametrize("seed", [7, 17])
def test_map_sources_made_by_polymorphic_producers_are_found(
    seed: int, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A sequence that only a polymorphic producer makes is a ``map`` source:
    its element is found by solving ``seq[?a]`` as a pattern goal (THEORY
    §2.2). Planning succeeds exactly when planning over the instances does."""
    if seed == 7 and native.load("planning") is not None:
        # Keep the imported reference available for explicit comparisons.
        def reject_fallback(*args: object) -> None:
            pytest.fail("the seed-7 catalogs should use native shallow search")

        monkeypatch.setattr("nca.planner._shallow", reject_fallback)
    unbox = fn("unbox", ["box[?a]"], "?a", lambda x: x)
    f = fn("f", ["c0.v1"], "c1.v1", str)
    route = plan([unbox, f], ("box[seq[c0.v1]]",), "seq[c1.v1]")
    assert isinstance(route, Map) and isinstance(route.source, Apply)
    assert route.source.module is unbox
    assert infer([unbox, f], ("box[seq[c0.v1]]",), route) == "seq[c1.v1]"

    rng = np.random.default_rng(seed)
    base = ["c0.v1", "c1.v1", "c2.v1"]
    universe = [*base, *(f"seq[{c}]" for c in base), *(f"box[{c}]" for c in base),
                *(f"box[seq[{c}]]" for c in base)]
    wide = [*universe, *(f"seq[box[{c}]]" for c in base), *(f"seq[seq[{c}]]" for c in base),
            *(f"box[box[{c}]]" for c in base)]
    goals = [t for t in wide if t.startswith("seq[")]
    # A map can lift a producer's output before a second map consumes
    # it. Include those lifted types in the ground source catalog.
    bindings = list(dict.fromkeys([*wide, *(f"seq[{t}]" for t in wide)]))
    generic = [("unbox", ["box[?a]"], "?a"), ("first", ["seq[?a]"], "?a"),
               ("wrap", ["?a"], "box[?a]")]
    planned = 0
    for trial in range(150):
        specs = [(f"m{k}", [str(rng.choice(universe))], str(rng.choice(universe)))
                 for k in range(int(rng.integers(1, 4)))]
        specs += [generic[i] for i in rng.permutation(len(generic))[:int(rng.integers(1, 4))]]
        modules = [fn(f"{specs[i][0]}-{trial}", specs[i][1], specs[i][2], lambda *x: x)
                   for i in rng.permutation(len(specs))]
        instances = [Fn(Manifest(m.manifest.module_id, "1.0.0",
                                 m.manifest.contract.instance((("a", t),))), m.fn)
                     if m.manifest.contract.variables else m
                     for m in modules
                     for t in (bindings if m.manifest.contract.variables else [""])]
        available = (str(rng.choice(universe)),)
        index = ProducerIndex(modules)
        for goal in rng.choice(goals, size=6):
            found = plan(modules, available, str(goal), fuel=4)
            assert found == _shallow(index, index.size, available, str(goal), 4), (goal, specs, available)
            expected = plan(instances, available, str(goal), fuel=4)
            assert (found is None) == (expected is None), (goal, specs, available)
            if found is not None:
                planned += 1
                assert infer(modules, available, found) == goal
    assert planned > 80


def test_cost_planners_price_every_instance_of_free_variables() -> None:
    """``plan_min`` and ``plan_pareto`` cost a contract with free variables at
    every instance pattern search determines, so they agree with the same
    planners over the expanded instances."""
    forget = Fn(Manifest("forget", "1.0.0", Contract(("box[?a]",), "c1.v1"), cost=1.0),
                lambda x: x)
    dear = Fn(Manifest("dear", "1.0.0", Contract(("c0.v1",), "box[c0.v1]"), cost=5.0), lambda x: x)
    cheap = Fn(Manifest("cheap", "1.0.0", Contract(("c0.v1",), "box[c2.v1]"), cost=1.0),
               lambda x: x)
    best = plan_min([forget, dear, cheap], ("c0.v1",), "c1.v1", length=1)
    assert best is not None and best[1] == 2.0
    assert isinstance(best[0], Apply) and best[0].binding == (("a", "c2.v1"),)

    rng = np.random.default_rng(5)
    universe, wide = _ground_terms(1), _ground_terms(2)
    generic = [("forget", ["box[?a]"], "c1.v1"), ("size", ["box[?a]", "c0.v1"], "c2.v1"),
               ("box", ["?a"], "box[?a]"), ("unbox", ["box[?a]"], "?a"),
               ("dup", ["?a"], "pair[?a,?a]")]
    compared = 0
    for trial in range(70):
        specs = [(f"m{k}", [str(rng.choice(universe))], str(rng.choice(universe)))
                 for k in range(int(rng.integers(1, 4)))]
        specs += [generic[i] for i in rng.permutation(len(generic))[:int(rng.integers(1, 5))]]
        modules = [Fn(Manifest(f"{name}-{trial}", "1.0.0", Contract(tuple(inputs), output),
                               cost=float(rng.integers(1, 5))), lambda *x: x)
                   for name, inputs, output in (specs[i] for i in rng.permutation(len(specs)))]
        errors = {m.manifest.ref: float(rng.integers(0, 3)) / 10 for m in modules}
        instances = [Fn(Manifest(m.manifest.module_id, "1.0.0",
                                 m.manifest.contract.instance((("a", t),)),
                                 cost=m.manifest.cost), m.fn)
                     if m.manifest.contract.variables else m
                     for m in modules
                     for t in (wide if m.manifest.contract.variables else [""])]
        available = (str(rng.choice(universe)), "c0.v1")
        for goal in [*rng.choice(wide, size=6), "c1.v1", "c2.v1"]:
            found = plan_min(modules, available, str(goal), length=1, fuel=3)
            expected = plan_min(instances, available, str(goal), length=1, fuel=3)
            assert (found is None) == (expected is None)
            if found is not None and expected is not None:
                compared += 1
                assert found[1] == expected[1]
                assert infer(modules, available, found[0]) == goal
                frontier = plan_pareto(modules, available, str(goal), 1, errors, fuel=3)
                reference = plan_pareto(instances, available, str(goal), 1, errors, fuel=3)
                assert [(o.cost, o.error) for o in frontier] == [
                    (o.cost, o.error) for o in reference]
    assert compared > 45


def test_free_bindings_retry_after_failed_closure(monkeypatch: pytest.MonkeyPatch) -> None:
    from nca import planner
    from nca.index import ProducerIndex

    expert = fn("forget", ["box[?a]"], INT, lambda value: value)
    index = ProducerIndex([expert])
    monkeypatch.setattr(planner, "rename_apart",
                        lambda contract, binding: ({"a": "fresh"}, tuple(map(parse_type, contract.inputs)),
                                                   parse_type(contract.output)))
    def solutions(*args: Any) -> Any:
        solved = {"fresh": parse_type(TEXT)}
        yield (Given("bad"),), solved
        yield (Given("good"),), solved
    monkeypatch.setattr(planner, "_solve_inputs", solutions)
    monkeypatch.setattr(planner, "_close",
                        lambda index, limit, node, binding, memo: None if node.type_id == "bad" else node)
    assert planner.free_bindings(index, (), expert, (), 3) == [(("a", TEXT),)]


def test_pattern_search_checks_later_input_after_binding_without_losing_alternatives() -> None:
    gate = fn("gate", ["trigger[?a]", "seq[?b]", "required[?a]"],
              "out.v1", lambda *args: None)
    needed = fn("needed", [TEXT], "required[text.v1]", lambda _: None)
    available = (f"seq[{INT}]", TEXT, "trigger[int.v1]", "trigger[text.v1]")
    assert plan_min([gate], available, "out.v1", length=1, fuel=4) is None
    modules = [gate, needed]
    result = plan_min(modules, available, "out.v1", length=1, fuel=4)
    assert result is not None and infer(modules, available, result[0]) == "out.v1"
    assert isinstance(result[0], Apply) and ("a", TEXT) in result[0].binding
    frontier = plan_pareto(modules, available, "out.v1", length=1, errors={}, fuel=4)
    assert frontier and frontier[0].cost == result[1]


def test_free_expert_ground_slot_pruning_keeps_solvable_instances() -> None:
    gate = Fn(Manifest("gate", "1.0.0", Contract(
        ("seq[?a]",), "out.v1", (((TEXT,), "missing.v1"),), ((0,),)),
        calls=(Calls(1, 0),)), lambda *args: None)
    wrap = fn("wrap", ["?a"], "seq[?a]", lambda value: [value])
    provider = fn("provider", [TEXT], "missing.v1", lambda value: value)
    available = (f"seq[{INT}]", INT)
    modules = [gate, wrap]
    assert plan(modules, available, "out.v1", fuel=5) is None
    assert plan_min(modules, available, "out.v1", 1, fuel=5) is None
    assert not plan_pareto(modules, available, "out.v1", 1, errors={}, fuel=5)
    modules.append(provider)
    route = plan(modules, available, "out.v1", fuel=5)
    cheapest = plan_min(modules, available, "out.v1", 1, fuel=5)
    frontier = plan_pareto(modules, available, "out.v1", 1, errors={}, fuel=5)
    assert route is not None and infer(modules, available, route) == "out.v1"
    assert cheapest is not None and infer(modules, available, cheapest[0]) == "out.v1"
    assert frontier and infer(modules, available, frontier[0].plan) == "out.v1"

    open_slot = Fn(Manifest("open-slot", "1.0.0", Contract(
        ("seq[?a]",), "out.v1", ((("?a",), "?a"),)), calls=(Calls(1, 0),)),
        lambda *args: None)
    assert plan([open_slot], available, "out.v1", fuel=3) is not None
    assert plan_min([open_slot], available, "out.v1", 1, fuel=3) is not None


def test_nested_pattern_prunes_only_unfillable_ground_slots() -> None:
    from nca import planner

    nested = Fn(Manifest("nested", "1.0.0", Contract(
        ("seq[?b]",), "seq[?b]", (((TEXT,), "missing.v1"),), ((0,),)),
        calls=(Calls(1, 0),)), lambda *args: None)
    provider = fn("provider", [TEXT], "missing.v1", lambda value: value)
    pattern = App("seq", (Var("x"),))
    for modules, expected in (([nested], False), ([nested, provider], True)):
        index = ProducerIndex(modules)
        solutions = planner._solutions(index, index.size, (f"seq[{INT}]",), pattern,
                                       {}, 3, index.memo(index.size))
        assert any(isinstance(partial, planner._Open) and partial.module is nested
                   for partial, _ in solutions) is expected


def test_nested_slot_grounded_by_output_unification() -> None:
    from nca import planner

    nested = Fn(Manifest("nested", "1.0.0", Contract(
        ("seq[?c]",), "pair[?a,?b]", ((("?a",), "missing.v1"),), ((0,),)),
        calls=(Calls(1, 0),)), lambda *args: None)
    provider = fn("provider", [INT], "missing.v1", lambda value: value)
    pattern = App("pair", (parse_type(INT), Var("x")))
    for modules, expected in (([nested], False), ([nested, provider], True)):
        index = ProducerIndex(modules)
        answers = planner._solutions(index, index.size, (f"seq[{TEXT}]",), pattern,
                                     {}, 3, index.memo(index.size))
        assert any(isinstance(partial, planner._Open) and partial.module is nested
                   for partial, _ in answers) is expected
    unresolved = Fn(Manifest("unresolved", "1.0.0", Contract(
        ("seq[?c]",), "pair[?a,?b]", ((("?b",), "missing.v1"),)),
        calls=(Calls(1, 0),)), lambda *args: None)
    index = ProducerIndex([unresolved])
    answers = planner._solutions(index, index.size, (f"seq[{TEXT}]",), pattern,
                                 {}, 3, index.memo(index.size))
    assert any(isinstance(partial, planner._Open) and partial.module is unresolved
               for partial, _ in answers)


def test_resolved_slot_follows_variable_aliases() -> None:
    from nca import planner

    nested = Fn(Manifest("nested-alias", "1.0.0", Contract(
        (), "pair[?a,?b]", ((("?a",), "missing.v1"),)), calls=(Calls(1, 0),)),
        lambda: None)
    scoped = ScopedName("a", 100)
    renaming = {"a": scoped}
    index = ProducerIndex([nested])
    memo = index.memo(index.size)
    assert planner._resolved_slots_possible(index, index.size, nested, renaming, {}, 3, memo)
    alias: dict[VarName, Term] = {scoped: Var("link"), "link": parse_type(INT)}
    assert not planner._resolved_slots_possible(index, index.size, nested, renaming, alias, 3, memo)
    provider = fn("provider", [INT], "missing.v1", lambda value: value)
    index = ProducerIndex([nested, provider])
    assert planner._resolved_slots_possible(index, index.size, nested, renaming, alias, 3,
                                            index.memo(index.size))


def test_pattern_search_at_one_depth_keeps_zero_input_producers() -> None:
    from nca import planner

    needs = fn("needs", [TEXT], INT, lambda value: 1)
    seed = fn("seed", [], INT, lambda: 2)
    index = ProducerIndex([needs, seed])
    memo = index.memo(index.size)
    results = list(planner._solutions(index, index.size, (), Var("goal"), {}, 1, memo))
    closed = [planner._close(index, index.size, partial, binding, memo)
              for partial, binding in results]
    assert closed == [Apply(seed, ())]
    available = list(planner._solutions(index, index.size, (TEXT,), Var("goal"), {}, 1, memo))
    assert any(partial == Given(TEXT) for partial, _ in available)


def test_single_pattern_input_preserves_answers_and_order() -> None:
    from nca import planner

    seed = fn("seed", [], INT, lambda: 1)
    index = ProducerIndex([seed])
    memo = index.memo(index.size)
    answers = list(planner._solve_inputs(index, index.size, (TEXT,), (Var("x"),), {}, 2, memo))
    closed = [(planner._close(index, index.size, args[0], binding, memo),
               format_type(planner.resolve(Var("x"), binding)))
              for args, binding in answers]
    assert closed == [(Given(TEXT), TEXT), (Apply(seed, ()), INT)]
    assert list(planner._solve_inputs(index, index.size, (), (Var("x"),), {}, 1, memo)) == []


def test_pattern_sequence_at_one_depth_needs_no_map_candidates(monkeypatch: pytest.MonkeyPatch) -> None:
    from nca import planner

    seed = fn("seed-sequence", [], f"seq[{INT}]", lambda: [])
    index = ProducerIndex([seed])
    memo = index.memo(index.size)

    def unexpected(*args: Any) -> Any:
        raise AssertionError("a map cannot be planned at depth one")

    monkeypatch.setattr(index, "element_candidates", unexpected)
    results = list(planner._solutions(index, index.size, (f"seq[{TEXT}]",),
                                      App("seq", (Var("element"),)), {}, 1, memo))
    closed = [planner._close(index, index.size, partial, binding, memo)
              for partial, binding in results]
    assert closed == [Given(f"seq[{TEXT}]"), Apply(seed, ())]


def test_pattern_helpers_stop_at_nonpositive_depth() -> None:
    from nca import planner

    loop = fn("loop", ["?a"], "seq[?a]", lambda value: [value])
    index = ProducerIndex([loop])
    memo = index.memo(index.size)
    assert planner._plan(index, index.size, (INT,), f"seq[{INT}]", -1) is None
    assert list(planner._solutions(index, index.size, (INT,), Var("goal"), {}, -1, memo)) == []
    assert planner.map_candidates(index, (), 0) == []


def test_renaming_preserves_inputs_output_and_slot_only_variables() -> None:
    from nca.index import rename_apart

    contract = Contract(("box[?a]", "?b"), "?b", ((("?c", "?a"), "?b"),))
    binding = (("b", INT),)
    first, inputs, output = rename_apart(contract, binding)
    second, _, _ = rename_apart(contract, binding)
    assert inputs == (App("box", (Var(first["a"]),)), parse_type(INT))
    assert format_type(output) == INT
    assert set(first) == {"a", "c"}
    assert set(first.values()).isdisjoint(second.values())
    with pytest.raises(ValueError, match="unresolved scoped variable"):
        format_type(inputs[0])


def test_generated_variable_cannot_collide_with_user_name(monkeypatch: pytest.MonkeyPatch) -> None:
    from nca import index as index_module

    producer = fn("nested", [], "box[seq[?a]]", lambda: None)
    index = ProducerIndex([producer])
    index.reachable((), index.size)
    monkeypatch.setattr(index_module, "_fresh", itertools.count(0))
    assert index.may_derive((), parse_type("box[?a_0]"), index.size)

    from nca import planner
    producer = fn("wrap", ["?a"], "box[seq[?a]]", lambda value: value)
    index = ProducerIndex([producer])
    monkeypatch.setattr(index, "pattern_candidates", lambda *args: [0])
    monkeypatch.setattr(index_module, "_fresh", itertools.count(0))
    memo = index.memo(index.size)
    partial, solved = next(planner._solutions(index, index.size, (INT,),
                                              parse_type("box[?a_0]"), {}, 3, memo))
    result = planner._close(index, index.size, partial, solved, memo)
    assert result is not None and infer([producer], (INT,), result) == f"box[seq[{INT}]]"


def test_instance_cache_preserves_binding_and_slot_relevance() -> None:
    contract = Contract(("?x",), "seq[?x]", ((("?x",), "?x"),), ((0,),))
    first = contract.instance((("x", TEXT),))
    assert first == Contract((TEXT,), f"seq[{TEXT}]", (((TEXT,), TEXT),), ((0,),))
    assert contract.instance((("x", INT),)).output == f"seq[{INT}]"
    assert contract.instance((("x", TEXT),)) is first
    assert contract.instance(()) is contract
