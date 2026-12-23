from dataclasses import dataclass, field
from types import SimpleNamespace
from typing import Any, Callable

import numpy as np
import pytest

from nca.abi import Contract, Manifest, Message, Request
from nca.kernel import Kernel
from nca.planner import Apply, Given, Map, plan, plan_stable, plan_stable_indexed
from nca.registry import Registry
from nca.router import infer
from nca.runtime import BudgetExceeded, execute
from nca.workspace import Workspace

TEXT = "text.v1"
INT = "int.v1"
PAIR = "int.pair.v1"


@dataclass
class Fn:
    manifest: Manifest
    fn: Callable[..., Any] = field(repr=False)

    def invoke(self, *inputs: Any) -> Any:
        return self.fn(*inputs)


def fn(module_id: str, inputs: list[str], output: str, f: Callable[..., Any],
       version: str = "1.0.0") -> Fn:
    return Fn(Manifest(module_id, version, Contract(tuple(inputs), output)), f)


def arithmetic_registry() -> Registry:
    registry = Registry()
    registry.install(fn("parse-int", [TEXT], INT, int))
    registry.install(fn("add", [INT, INT], INT, lambda a, b: a + b))
    return registry


def test_planner_composes_by_type() -> None:
    registry = arithmetic_registry()
    result = plan(registry.modules(), (TEXT,), INT)
    assert isinstance(result, Apply)
    assert result.module.manifest.module_id == "parse-int"
    assert result.args == (Given(TEXT),)


def test_inline_expert_shares_budget_and_risk_ledger() -> None:
    from nca.runtime import InlineExpert, RiskLedger
    from nca.compile import NotCompilable, compile_route

    class Increment:
        manifest = Manifest("example.increment", "1", Contract((INT,), INT), effects=frozenset())
        def invoke(self, value: int) -> int:
            return value + 1
        def risk(self, output: int, value: int) -> float:
            return 0.01

    step = Increment()
    inner = Apply(step, (Apply(step, (Given(INT, 0),)),))
    expert = InlineExpert(Manifest("example.route", "1", Contract((INT,), INT),
                                   effects=frozenset()), inner)
    route = Apply(expert, (Given(INT, 0),))
    inputs = (Message(INT, 5, "input"),)
    direct_ledger, wrapped_ledger = RiskLedger(), RiskLedger()
    assert execute(inner, inputs, Workspace(), 2, ledger=direct_ledger).payload == 7
    assert execute(route, inputs, Workspace(), 2, ledger=wrapped_ledger).payload == 7
    assert wrapped_ledger.charge == direct_ledger.charge
    assert len(wrapped_ledger.invocations) == len(direct_ledger.invocations) == 2
    with pytest.raises(BudgetExceeded):
        execute(route, inputs, Workspace(), 1)
    with pytest.raises(BudgetExceeded):
        execute(route, inputs, Workspace(), 2, cost_budget=1)
    with pytest.raises(NotCompilable):
        compile_route(route, (INT,))


def test_planner_fails_without_capability() -> None:
    assert plan(arithmetic_registry().modules(), (TEXT,), PAIR) is None


def test_execute_records_provenance() -> None:
    registry = Registry()
    registry.install(fn("pair", [TEXT], PAIR, lambda s: tuple(map(int, s.split("+")))))
    registry.install(fn("sum", [PAIR], INT, lambda p: p[0] + p[1]))
    workspace = Workspace()
    source = Message(TEXT, "7+5", producer="input")

    graph = plan(registry.modules(), (TEXT,), INT)
    result = execute(graph, {TEXT: source}, workspace, budget=10)

    assert result.payload == 12
    chain = [m.producer for m in workspace.provenance(result.message_id)]
    assert chain == ["input", "pair@1.0.0", "sum@1.0.0"]


def test_replacement_requires_same_contract() -> None:
    registry = arithmetic_registry()
    registry.replace(fn("parse-int", [TEXT], INT, lambda s: int(s.strip()), version="2.0.0"))
    graph = plan(registry.modules(), (TEXT,), INT)
    assert execute(graph, {TEXT: Message(TEXT, " 3 ", "input")}, Workspace(), 1).payload == 3

    with pytest.raises(ValueError):
        registry.replace(fn("parse-int", [TEXT], TEXT, str))


def test_budget_exhaustion_rolls_back() -> None:
    registry = Registry()
    registry.install(fn("pair", [TEXT], PAIR, lambda s: (1, 2)))
    registry.install(fn("sum", [PAIR], INT, sum))
    workspace = Workspace()
    workspace.post(source := Message(TEXT, "x", "input"))
    graph = plan(registry.modules(), (TEXT,), INT)

    with pytest.raises(BudgetExceeded):
        execute(graph, {TEXT: source}, workspace, budget=1)
    assert len(workspace) == 1


def test_workspace_rejects_unknown_parents() -> None:
    with pytest.raises(ValueError):
        Workspace().post(Message(INT, 1, "x", parents=("msg:missing",)))


def test_shallow_planner_and_stable_routing() -> None:
    # A new longer detour does not beat a shallower existing route.
    need1 = fn("need1", ["t1"], "t0", lambda x: x)
    from2 = fn("from2", ["t2"], "t0", lambda x: x)
    make1 = fn("make1", ["t2"], "t1", lambda x: x)
    avail = ("t2",)

    before = plan([need1, from2], avail, "t0")
    after = plan([need1, from2, make1], avail, "t0")
    assert before.module is from2 and after.module is from2

    assert plan_stable([need1, from2, make1], avail, "t0") == before

    # A newly installed shallower route can still reroute the plain planner.
    before = plan([need1, make1], avail, "t0")
    after = plan([need1, make1, from2], avail, "t0")
    assert before.module is need1 and after.module is from2
    assert plan_stable([need1, make1, from2], avail, "t0") == before


def test_stable_prefix_includes_declaration_enabling_a_nested_map() -> None:
    from nca.index import ProducerIndex

    # A single map over all four steps exceeds the depth bound. A
    # declaration makes the intermediate sequence a candidate source,
    # even though its own input is unavailable.
    modules = [fn(f"step{i}", [f"t{i}"], f"t{i+1}", lambda value: value) for i in range(4)]
    index = ProducerIndex(modules)
    available = ("seq[t0]",)
    goal = "seq[t4]"
    assert plan_stable_indexed(index, available, goal, fuel=5) is None
    index.append(fn("candidate", ["absent"], "seq[t2]", lambda value: value))
    route = plan_stable_indexed(index, available, goal, fuel=5)
    assert isinstance(route, Map) and isinstance(route.source, Map)
    assert infer(modules, available, route) == goal
    assert index.planner.stable(available, goal, 5, frozenset()) == (5, route)
    index.append(fn("shortcut", ["seq[t0]"], goal, lambda value: value))
    assert plan_stable_indexed(index, available, goal, fuel=5) is route


def test_an_earlier_prefix_wins_over_a_later_shortcut_with_required_inputs() -> None:
    combine = fn("combine", ["intermediate", "note"], "result", lambda x, y: (x, y))
    prepare = fn("prepare", ["sample"], "intermediate", lambda x: x)
    shortcut = fn("shortcut", ["sample", "note"], "result", lambda x, y: (x, y))
    generic = fn("generic", ["wrapped[?x]"], "?x", lambda x: x)
    registry = Registry()
    for module in (combine, prepare, shortcut, generic):
        registry.install(module)
    route = plan_stable_indexed(
        registry.index, ("sample", "note"), "result", fuel=8, required=frozenset({0, 1})
    )
    assert route == Apply(combine, (Apply(prepare, (Given("sample"),)), Given("note")))


def test_map_applies_elementwise_composition() -> None:
    registry = Registry()
    registry.install(fn("split", [TEXT], "seq[text.v1]", lambda s: s.split(",")))
    registry.install(fn("parse-int", [TEXT], INT, int))
    registry.install(fn("double", [INT], "int.even.v1", lambda x: 2 * x))
    registry.install(fn("sum", ["seq[int.even.v1]"], INT, sum))
    workspace = Workspace()

    graph = plan(registry.modules(), (TEXT,), "seq[int.even.v1]")
    assert isinstance(graph, Map) and graph.element == TEXT

    total = plan(registry.modules(), ("csv.v1",), INT)
    assert total is None

    result = execute(graph, {TEXT: Message(TEXT, "1,2,3", "input")}, workspace, budget=7)
    assert result.type_id == "seq[int.even.v1]"
    assert result.payload == [2, 4, 6]
    with pytest.raises(BudgetExceeded):
        execute(graph, {TEXT: Message(TEXT, "1,2,3", "input")}, workspace, budget=6)


def test_requests_are_resolved_by_the_kernel_without_the_requester() -> None:
    from nca.abi import Request
    from nca.kernel import Kernel
    from nca.runtime import UnresolvedRequest

    def unsure(x: int) -> int | Request:
        return x if x % 2 == 0 else Request(INT, {TEXT: str(x)})

    requester = fn("unsure", [TEXT], INT, lambda s: unsure(int(s)))
    fallback = fn("parse-int", [TEXT], INT, lambda s: 100 + int(s))
    modules = [requester, fallback]
    kernel = Kernel(modules)
    route = plan(modules, (TEXT,), INT)
    assert route.module is requester

    workspace = Workspace()
    assert execute(route, {TEXT: Message(TEXT, "4", "input")}, workspace, 5, kernel).payload == 4
    assert kernel.requests == 0
    result = execute(route, {TEXT: Message(TEXT, "3", "input")}, workspace, 5, kernel)
    assert result.payload == 103 and kernel.requests == 1
    assert [m.producer for m in workspace.provenance(result.message_id)][-2:] == \
        ["parse-int@1.0.0", "unsure@1.0.0+kernel"]

    with pytest.raises(UnresolvedRequest):
        execute(route, {TEXT: Message(TEXT, "3", "input")}, Workspace(), 5, Kernel([requester]))
    with pytest.raises(UnresolvedRequest):
        execute(route, {TEXT: Message(TEXT, "3", "input")}, Workspace(), 5)


def test_a_repeated_request_asks_the_planner_once(monkeypatch: pytest.MonkeyPatch) -> None:
    kernel = Kernel([fn("m", ["a"], "b", str), fn("n", ["b"], "c", str)])
    request = Request("c", (("a", 0),))
    found = kernel.plan(request)
    planner, calls = kernel._library.planner, []
    native = planner.kernel

    def resolve(*question: Any) -> Any:
        calls.append(question)
        return native.resolve(*question)

    # The kernel of a planner that knows nothing but how to resolve.
    monkeypatch.setattr(planner, "kernel", SimpleNamespace(resolve=resolve, PlannerError=native.PlannerError))
    assert found is not None and kernel.plan(request) is found
    assert kernel.plan(Request("b", (("c", 0),))) is None
    assert len(calls) == 2


def test_request_inputs_are_ordered_pairs_that_may_share_a_type() -> None:
    from nca.abi import Request

    assert Request(INT, {TEXT: "1"}).inputs == ((TEXT, "1"),)
    both = Request(INT, ((TEXT, "1"), (TEXT, "2")))
    assert both.types == (TEXT, TEXT) and both.inputs[1] == (TEXT, "2")
    with pytest.raises(ValueError):
        Request(INT, (TEXT,))


def test_nested_request_chains_terminate() -> None:
    from nca.abi import Request
    from nca.kernel import Kernel
    from nca.runtime import UnresolvedRequest

    always_ask = [fn(f"ask{i}", [TEXT], INT, lambda s: Request(INT, {TEXT: s}))
                  for i in range(4)]
    kernel = Kernel(always_ask)
    route = plan(always_ask, (TEXT,), INT)
    with pytest.raises(UnresolvedRequest):
        execute(route, {TEXT: Message(TEXT, "1", "input")}, Workspace(), 100, kernel)
    assert kernel.requests == len(always_ask)


def test_consumer_declared_irrelevance_skips_resolution() -> None:
    from nca.abi import Request
    from nca.kernel import Kernel

    @dataclass
    class Chooser:
        manifest: Manifest = field(default_factory=lambda: Manifest(
            "choose", "1.0.0", Contract((INT, "flag.v1"), "choice.v1")))

        def relevant(self, index: int, provisional: list) -> bool:
            return index != 0 or provisional[1]

        def invoke(self, value: int, flag: bool) -> int:
            return value if flag else -1

    requester = fn("unsure", [TEXT], INT, lambda s: Request(INT, {TEXT: s}, provisional=0))
    fallback = fn("parse-int", [TEXT], INT, int)
    flag = fn("flag", [TEXT], "flag.v1", lambda s: s.startswith("+"))
    modules = [requester, flag, Chooser(), fallback]
    route = plan(modules, (TEXT,), "choice.v1")
    assert route.module.manifest.module_id == "choose"

    kernel = Kernel(modules)
    workspace = Workspace()
    assert execute(route, {TEXT: Message(TEXT, "7", "input")}, workspace, 9, kernel).payload == -1
    assert kernel.requests == 0
    assert any(m.type_id == "kernel.skipped" for m in workspace.messages())
    assert execute(route, {TEXT: Message(TEXT, "+7", "input")}, Workspace(), 9, kernel).payload == 7
    assert kernel.requests == 1


def test_continuation_requests_resume_with_sub_results() -> None:
    from collections.abc import Generator

    from nca.abi import Request
    from nca.kernel import Kernel

    def split(text: str) -> Generator[Request, int, tuple[int, int]]:
        left, right = text.split("+")
        a = yield Request(INT, {TEXT: left})
        b = yield Request(INT, {TEXT: right})
        return (a, b)

    modules = [fn("split", [TEXT], PAIR, split), fn("parse-int", [TEXT], INT, int)]
    kernel = Kernel(modules)
    graph = plan_stable(modules, (TEXT,), PAIR)
    workspace = Workspace()
    result = execute(graph, {TEXT: Message(TEXT, "7+5", "input")}, workspace, 10, kernel)
    assert result.payload == (7, 5)
    assert kernel.requests == 2
    assert sum(m.type_id == "kernel.request" for m in workspace.messages()) == 2


def test_slots_are_planned_and_called_through_the_kernel() -> None:
    from nca.abi import Calls

    @dataclass
    class Both:
        manifest: Manifest = field(default_factory=lambda: Manifest(
            "both", "1.0.0", Contract((INT,), PAIR, (((INT,), "int.next.v1"),)), cost=1.0,
            calls=(Calls(2.0),)))

        def invoke(self, step: Callable[[int], int], value: int) -> tuple[int, int]:
            return step(value), step(-value)

    inc = fn("inc", [INT], "int.next.v1", lambda x: x + 1)
    modules = [Both(), fn("parse-int", [TEXT], INT, int), inc]
    route = plan_stable(modules, (TEXT,), PAIR)
    assert route == Apply(modules[0], (Apply(modules[1], (Given(TEXT),)),),
                          (Apply(inc, (Given(INT),)),))
    assert infer(modules, (TEXT,), route) == PAIR
    assert infer(modules, (TEXT,), Apply(modules[0], route.args)) is None
    assert plan_stable(modules[:2], (TEXT,), PAIR) is None
    workspace = Workspace()
    result = execute(route, {TEXT: Message(TEXT, "5", "input")}, workspace, budget=4)
    assert result.payload == (6, -4) and workspace.spent == 4.0
    with pytest.raises(BudgetExceeded):
        execute(route, {TEXT: Message(TEXT, "5", "input")}, Workspace(), budget=3)


def test_budgeted_recursion_is_paid_and_refused_never_wrong() -> None:
    """``NCA.serve``: a recursive expert within its budget answers correctly;
    with too little budget it is refused, never wrong."""
    from collections.abc import Generator

    from nca.abi import Request
    from nca.kernel import Kernel
    from nca.runtime import UnresolvedRequest, attempt

    def total(values: tuple[int, ...]) -> Generator[Request, int, int]:
        if len(values) <= 1:
            return sum(values)
        half = len(values) // 2
        left = yield Request(INT, {"ints.v1": values[:half]})
        right = yield Request(INT, {"ints.v1": values[half:]})
        return left + right

    summer = Fn(Manifest("sum", "1.0.0", Contract(("ints.v1",), INT), cost=2.0), total)
    route = Apply(summer, (Given("ints.v1"),))
    values = tuple(range(1, 17))
    needed = 2.0 * (2 * len(values) - 1)
    for budget in (needed, needed + 7):
        workspace = Workspace()
        result = attempt(route, {"ints.v1": Message("ints.v1", values, "input")}, workspace,
                         10_000, Kernel([summer], recursive=True), cost_budget=budget)
        assert result is not None and result.payload == sum(values)
        assert workspace.spent == needed
    for budget in (0.0, 1.0, needed - 2):
        workspace = Workspace()
        assert attempt(route, {"ints.v1": Message("ints.v1", values, "input")}, workspace,
                       10_000, Kernel([summer], recursive=True), cost_budget=budget) is None
        assert workspace.spent <= budget
    with pytest.raises(UnresolvedRequest):
        execute(route, {"ints.v1": Message("ints.v1", values, "input")}, Workspace(), 10_000,
                Kernel([summer]))


def test_extending_registry_supports_an_unrelated_task_without_rerouting() -> None:
    registry = Registry()
    registry.install(fn("tokenize-weather", ["weather.report.v1"], "weather.words.v1", str.split))
    registry.install(fn("summarize-weather", ["weather.words.v1"], "weather.summary.v1",
                        lambda words: "/".join(words)))
    weather = plan_stable(registry.modules(), ("weather.report.v1",), "weather.summary.v1")
    assert weather is not None
    assert execute(weather, {"weather.report.v1": Message("weather.report.v1", "rain north", "input")},
                   Workspace(), budget=4).payload == "rain/north"

    registry.install(fn("music-describe", ["music.notes.v1"], "music.description.v1",
                        lambda notes: ",".join(notes)))
    assert plan_stable(registry.modules(), ("weather.report.v1",), "weather.summary.v1") == weather
    music = plan_stable(registry.modules(), ("music.notes.v1",), "music.description.v1")
    assert music is not None
    assert execute(music, {"music.notes.v1": Message("music.notes.v1", ["C", "G"], "input")},
                   Workspace(), budget=4).payload == "C,G"
    registry.uninstall("music-describe")
    assert plan_stable(registry.modules(), ("music.notes.v1",), "music.description.v1") is None


def test_registry_index_survives_installation_replacement_and_removal() -> None:
    """The registry's index, kept across installations with its cached plans,
    plans exactly like an index built afresh at every step (Theorem 12.18).
    Removal keeps the plans cached for the modules installed before the
    removed one."""
    rng = np.random.default_rng(4)
    names = [f"t{i}.v1" for i in range(6)]
    types = [*names, *(f"seq[{t}]" for t in names)]
    for trial in range(20):
        registry = Registry()
        goals = [str(g) for g in rng.choice(types, size=8)]
        available = tuple(str(t) for t in rng.choice(types, size=2))
        for step in range(12):
            installed = registry.modules()
            action = rng.random()
            if installed and action < 0.15:
                registry.uninstall(installed[int(rng.integers(len(installed)))].manifest.module_id)
            elif installed and action < 0.3:
                old = installed[int(rng.integers(len(installed)))]
                registry.replace(Fn(old.manifest, lambda *x: x))
            else:
                inputs = [str(t) for t in rng.choice(types, size=int(rng.integers(0, 3)))]
                output = str(rng.choice(types))
                if rng.random() < 0.2:
                    inputs, output = ["seq[?a]"], "seq[?a]"
                elif rng.random() < 0.1:
                    inputs, output = ["seq[?a]", "?s"], "?s"
                registry.install(fn(f"m{step}-{trial}", inputs, output, lambda *x: x))
            for goal in goals:
                kept = plan_stable_indexed(registry.index, available, goal, fuel=4)
                fresh = plan_stable(registry.modules(), available, goal, fuel=4)
                assert kept == fresh
                if kept is not None:
                    assert infer(registry.modules(), available, kept) == goal


def test_uninstalling_keeps_plans_for_earlier_modules() -> None:
    registry = Registry()
    for k in range(3):
        registry.install(fn(f"m{k}", [f"t{k}.v1"], f"t{k + 1}.v1", lambda x: x))
    route = plan_stable_indexed(registry.index, ("t0.v1",), "t2.v1")
    assert route is not None
    registry.uninstall("m2")
    assert plan_stable_indexed(registry.index, ("t0.v1",), "t2.v1") == route
    registry.uninstall("m0")
    assert plan_stable_indexed(registry.index, ("t0.v1",), "t2.v1") is None


def test_workspace_identity_admission_does_not_compare_payloads() -> None:
    class Opaque:
        def __eq__(self, other: Any) -> bool:
            raise AssertionError("workspace must not compare opaque payloads")

    workspace = Workspace()
    original = Message(TEXT, Opaque(), "input", message_id="stable")
    collision = Message(TEXT, Opaque(), "input", message_id="stable")
    workspace.post(original)
    snapshot = workspace.snapshot()
    workspace.post(original)
    assert workspace.snapshot() == snapshot
    with pytest.raises(ValueError, match="identifier"):
        workspace.post(collision)
    workspace.rollback(snapshot)
    assert workspace.get("stable") is original
    assert workspace.messages() == [original]


@pytest.mark.parametrize("snapshot", [-1, 2, True, False, 1.5, "1", None])
def test_invalid_workspace_rollback_cannot_mutate_history(snapshot: Any) -> None:
    workspace = Workspace()
    original = Message(TEXT, "kept", "input")
    workspace.post(original)
    with pytest.raises(ValueError, match="snapshot"):
        workspace.rollback(snapshot)
    assert workspace.messages() == [original] and workspace.get(original.message_id) is original


@pytest.mark.parametrize("mapping", [False, True])
def test_runtime_rejects_input_identity_collision_before_invocation(mapping: bool) -> None:
    workspace = Workspace()
    original = Message(TEXT, "original", "input", message_id="stable")
    collision = Message(TEXT, "replacement", "input", message_id="stable")
    workspace.post(original)
    calls: list[str] = []
    module = fn("observe", [TEXT], INT, lambda value: calls.append(value) or 1)
    inputs = {TEXT: collision} if mapping else (collision,)
    with pytest.raises(ValueError, match="identifier"):
        execute(Apply(module, (Given(TEXT),)), inputs, workspace, 1)
    assert calls == [] and workspace.spent == 0
    assert workspace.messages() == [original] and workspace.get("stable") is original


def test_input_batch_collision_rolls_back_fresh_admissions_only() -> None:
    workspace = Workspace()
    anchor = Message(TEXT, "kept", "input")
    workspace.post(anchor)
    first = Message(TEXT, "first", "input", message_id="new")
    second = Message(TEXT, "second", "input", message_id="new")
    with pytest.raises(ValueError, match="identifier"):
        execute(Given(TEXT), (first, second), workspace, 0)
    assert workspace.messages() == [anchor]
    assert "new" not in workspace and workspace.get(anchor.message_id) is anchor
    assert execute(Given(TEXT), (anchor, anchor), workspace, 0) is anchor
    assert workspace.messages() == [anchor]


def test_workspace_suffix_restoration_matches_finite_reference_traces() -> None:
    from itertools import product

    messages = (Message(TEXT, "first", "input", message_id="a"),
                Message(TEXT, "second", "input", parents=("a",), message_id="b"),
                Message(TEXT, "collision", "input", message_id="a"))
    for commands in product(range(5), repeat=5):
        workspace = Workspace()
        expected: list[Message] = []
        index: dict[str, Message] = {}
        snapshot = 0
        for command in commands:
            if command < 3:
                message = messages[command]
                old = index.get(message.message_id)
                invalid = ((old is not None and old is not message)
                           or (old is None and any(parent not in index for parent in message.parents)))
                if invalid:
                    with pytest.raises(ValueError):
                        workspace.post(message)
                else:
                    workspace.post(message)
                    if old is None:
                        expected.append(message)
                        index[message.message_id] = message
            elif command == 3:
                snapshot = len(expected)
                assert workspace.snapshot() == snapshot
            else:
                workspace.rollback(snapshot)
                for message in expected[snapshot:]:
                    del index[message.message_id]
                del expected[snapshot:]
            # workspace_extension_retains / workspace_suffix_restores / workspace_log_restores
            assert len(workspace.messages()) == len(expected)
            assert all(a is b for a, b in zip(workspace.messages(), expected, strict=True))
            for key in ("a", "b"):
                assert (key in workspace) == (key in index)
                if key in index:
                    assert workspace.get(key) is index[key]
