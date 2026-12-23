"""Requests are proposed from typed evidence independently of a fixed output vocabulary."""
import random
from types import SimpleNamespace

import pytest

from nca import native
from nca.abi import Contract, Manifest, Message, Request
from nca.kernel import Kernel
from nca.memory import WorkingMemory
from nca.planner import RoutePlanner, RouteRequests
from nca.planner.requests import RequestTemplates, bound_route
from nca.planner.terms import UnsupportedContract
from nca.thinking import Opinion, Thought, think, through
from nca.workspace import Workspace
from reference import planning_reference, requests_reference


def test_live_template_index_binds_values_and_respects_type_variable_agreement() -> None:
    kernel = Kernel([])
    index = kernel.templates
    contract = Contract(("box[?x]", "?x"), "reading[?x]")
    providers = [SimpleNamespace(manifest=Manifest(name, "1", contract)) for name in ("first", "second")]
    evidence = [Message(t, v, "observed") for t, v in (("box[a]", 1), ("a", 2), ("a", 3), ("b", 4))]
    assert list(index.requests(evidence)) == []
    kernel.install(providers)
    assert list(index.requests(evidence)) == [
        Request("reading[a]", (("box[a]", 1), ("a", value))) for value in (2, 3)]


def test_concept_asks_for_a_new_result_then_uses_its_content() -> None:
    kernel = Kernel([])
    templates = kernel.templates

    class Reader:
        cost = 1.

        def think(self, memory: WorkingMemory) -> Opinion:
            requests = templates.requests([memory.back("input", 0)])
            for request in requests:
                if request.type_id in memory.scratch:
                    return Opinion([1.], [memory.scratch.read(request.type_id)])
                return Opinion([1.], [request])
            return Opinion([1.], ["default"])

    reader = Reader()
    def choose(value: int) -> Thought:
        memory = WorkingMemory({"input": 1})
        memory.write("input", Message("source", value, "observed"))
        return think([reader], memory, budget=4., ask=through(kernel, Workspace(), budget=2))

    assert choose(4).out == "default"
    kernel.install([SimpleNamespace(manifest=Manifest("late", "1", Contract(("source",), "fresh")),
                                    invoke=lambda value: value)])
    for value in (4, 7):
        result = choose(value)
        assert result.out == value and result.asks == 1


def test_request_can_select_a_late_provider_and_bind_repeated_types_in_order() -> None:
    contract = Contract(("x", "x"), "y")
    old = SimpleNamespace(manifest=Manifest("old", "1", contract), invoke=lambda a, b: 0)
    new = SimpleNamespace(manifest=Manifest("new", "1", contract), invoke=lambda a, b: (a, b))
    kernel = Kernel([old])
    ask = through(kernel, Workspace(), budget=4)
    args = (("x", 5), ("x", 3))
    request = Request("y", args, provider=new.manifest.ref)
    assert ask(request).value is None
    kernel.install([new])
    assert ask(request).value == (5, 3)
    assert ask(Request("y", args)).value == 0
    assert kernel.resolve(request, ("new",)) is None
    assert ask(Request("z", args, provider=new.manifest.ref)).value is None
    assert ask(Request("y", (("z", 5), ("x", 3)), provider=new.manifest.ref)).value is None


def test_binding_budget_bounds_unsuccessful_search_and_preserves_first_solution() -> None:
    expert = SimpleNamespace(manifest=Manifest("late", "1", Contract(("a", "a"), "b")))
    templates = Kernel([expert]).templates
    values = [Message("a", i, "observed") for i in (0, 1)]
    assert list(templates.candidates(values, work=2)) == []
    prefix = [candidate.request for candidate in templates.candidates(values, work=4)]
    assert prefix == list(templates.requests(values))[:2]


def test_install_preserves_exclusions_and_borrowed_library_snapshot() -> None:
    from nca.index import ProducerIndex

    original = SimpleNamespace(manifest=Manifest("original", "1", Contract(("x",), "y")))
    late = SimpleNamespace(manifest=Manifest("late", "1", Contract(("x",), "z")))
    borrowed = ProducerIndex([original])
    kernel = Kernel([original], index=borrowed)
    request = Request("z", (("x", 1),))
    assert kernel.resolve(request, ()) is None
    assert kernel.resolve(request, ("original",)) is None
    kernel.install([late])
    assert kernel.resolve(request, ("original",)).module is late
    assert kernel.resolve(request, ()).module is late
    assert kernel.resolve(request, ("late",)) is None
    assert borrowed.size == 1


def test_interpretation_uses_the_answer_even_if_a_constant_was_installed_first() -> None:
    constant = SimpleNamespace(manifest=Manifest("early", "1", Contract((), "action")), invoke=lambda: 0)
    kernel = Kernel([constant], acquire=lambda contract: pytest.fail("proposal triggered acquisition"))
    required = Request("action", (("unfamiliar", 8),), required=frozenset({0}))
    assert kernel.plan(required) is None and kernel.requests == 0
    kernel.install([SimpleNamespace(manifest=Manifest("late", "1", Contract(("unfamiliar",), "action")),
                                    invoke=lambda value: value)])
    ask = through(kernel, Workspace(), budget=3)
    assert ask(required).value == 8
    assert ask(Request("action", required.inputs)).value == 0


def test_bound_request_cannot_load_weights_after_budget_refusal() -> None:
    from nca.loader import ExpertStore, LazyExpert

    store = ExpertStore(budget=32)
    expert = LazyExpert(Manifest("priced", "1", Contract(("x",), "y"), cost=5.),
                        lambda: SimpleNamespace(invoke=lambda x: x), 32, store)
    kernel = Kernel([expert])
    request = Request("y", (("x", 7),), provider=expert.manifest.ref)
    assert through(kernel, Workspace(), budget=4, cost_budget=4.)(request).value is None
    assert store.stats.loads == 0
    assert through(kernel, Workspace(), budget=4, cost_budget=5.)(request).value == 7
    assert store.stats.loads == 1


def test_a_bound_request_calls_the_expert_it_names_unless_that_waits_itself() -> None:
    module = SimpleNamespace(manifest=Manifest("direct", "1", Contract(("?a",), "box[?a]")))
    kernel = Kernel([module])
    args = (("sample", 4),)
    assert kernel.plan(Request("box[sample]", args, provider=module.manifest.ref)).module is module
    assert kernel.plan(Request("box[sample]", args, provider=module.manifest.ref), ("direct",)) is None
    assert kernel.plan(Request("box[sample]", args)).module is module
    assert kernel.plan(Request("box[sample]", args, provider="absent@1")) is None
    # A reference that two experts have names neither.
    kernel.install([SimpleNamespace(manifest=module.manifest)])
    assert kernel.plan(Request("box[sample]", args, provider=module.manifest.ref)) is None
    assert kernel.plan(Request("box[sample]", args)).module is module


def test_bound_request_with_a_slot_still_uses_the_chain_filtered_index() -> None:
    member = SimpleNamespace(manifest=Manifest("member", "1", Contract(("a",), "b")))
    owner = SimpleNamespace(manifest=Manifest("owner", "1", Contract((), "result", ((("a",), "b"),))))
    kernel = Kernel([owner, member])
    request = Request("result", (), provider=owner.manifest.ref)
    assert kernel.plan(request).slots[0].module is member
    assert kernel.plan(request, ("member",)) is None


def _type(rng: random.Random, depth: int, variables: str) -> str:
    if variables and rng.random() < .35:
        return "?" + rng.choice(variables)
    if depth == 0 or rng.random() < .5:
        return rng.choice("abc")
    name = rng.choice(["seq", "box", "pair", "a"])
    return f"{name}[{','.join(_type(rng, depth - 1, variables) for _ in range(1 + (name == 'pair')))}]"


def _library(rng: random.Random) -> list[SimpleNamespace]:
    modules = []
    for number in range(rng.randint(1, 7)):
        variables = rng.choice(["", "x", "xy"])
        slots = ((("a",), _type(rng, 1, variables)),) * (rng.random() < .2)
        contract = Contract(tuple(_type(rng, 2, variables) for _ in range(rng.randint(0, 3))),
                            _type(rng, 2, variables), slots)
        modules.append(SimpleNamespace(manifest=Manifest(f"m{number}", "1", contract)))
    return modules + modules[:1]


@pytest.mark.skipif(native.load("planner") is None, reason="needs the planner extension")
def test_native_discovery_finds_what_the_reference_finds() -> None:
    rng, offered = random.Random(7), 0
    for _ in range(400):
        modules = _library(rng)
        templates = RequestTemplates(modules[:2])
        rows = [[Message(_type(rng, 2, ""), place, "observed") for place in range(rng.randint(0, 4))] for _ in range(3)]
        for work in (None, 0, rng.randint(1, 30)):
            for evidence in rows:
                expected = list(requests_reference.candidates(templates, evidence, work))
                assert list(templates.candidates(evidence, work=work)) == expected
                offered += len(expected)
        for module in modules[2:]:
            templates.add(module)
        work, most = rng.choice([None, 20]), rng.choice([None, 0, 2])
        found = templates.offers([[message.type_id for message in row] for row in rows], work=work, most=most)
        first = place = 0
        for row, stop in enumerate(found.ends):
            answers = []
            for offer in range(first, stop):
                inputs = len(found.planner.modules[found.modules[offer]].manifest.contract.inputs)
                answers.append((found.planner.type_name(found.outputs[offer]), tuple(found.places[place:place + inputs]),
                                templates.providers(found.modules[offer])))
                place += inputs
            assert place == found.place_ends[row]
            assert answers == [
                (candidate.request.type_id, tuple(payload for _, payload in candidate.request.inputs), candidate.providers)
                for candidate in requests_reference.candidates(templates, rows[row], work)][:most]
            first = stop
    assert offered > 1000


@pytest.mark.skipif(native.load("planner") is None, reason="needs the planner extension")
@pytest.mark.parametrize("kind", ["?a", "box[?a]", "box[", "a\nb"])
def test_evidence_that_is_no_ground_type_is_refused(kind: str) -> None:
    templates = RequestTemplates(_library(random.Random(9)))
    with pytest.raises(UnsupportedContract):
        next(templates.candidates([Message(kind, 0, "observed")]))
    with pytest.raises(ValueError):
        templates.offers([[kind]])


@pytest.mark.skipif(native.load("planner") is None, reason="needs the planner extension")
def test_a_batch_of_calls_gives_what_each_call_gives_alone() -> None:
    rng, answered = random.Random(8), 0
    for _ in range(300):
        modules = _library(rng)[:-1]
        index, fuel = planning_reference.ProducerIndex(modules), rng.randint(0, 4)
        called = [rng.randrange(len(modules)) for _ in range(6)]
        requests, expected = [], []
        for place in called:
            contract = modules[place].manifest.contract
            instance = contract.instance(tuple((name, rng.choice(["a", "b", "seq[a]"]))
                                               for name in sorted(contract.variables)))
            requests.append((instance.inputs if rng.random() < .8 else ("a",), instance.output))
            expected.append(requests_reference.bound_route(modules[place], *requests[-1], index, fuel))
            if not contract.slots:
                assert bound_route(modules[place], *requests[-1], None, fuel) == expected[-1]
        routes = RoutePlanner.available(modules).routes(RouteRequests(requests, called=called), fuel)
        assert list(routes) == expected
        answered += sum(plan is not None for plan in expected)
    assert answered > 300


def test_a_provider_with_a_slot_needs_the_modules_its_slot_may_use() -> None:
    owner = SimpleNamespace(manifest=Manifest("owner", "1", Contract((), "result", ((("a",), "b"),))))
    with pytest.raises(ValueError, match="requires a producer index"):
        bound_route(owner, (), "result", None, 8)
