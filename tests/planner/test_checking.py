"""The kernel's check of plans that somebody else wrote against the recursive one, on plans that fit and on broken ones."""

from dataclasses import replace
from random import Random

import pytest

from nca.abi import Contract, Module, TypeId
from nca.planner import Apply, Given, Map, Plan, plan
from nca.planner.terms import plan_postorder, uses
from nca.router import infer
from reference import checking_reference, plan_terms
from test_route_planner import declared, random_library, random_request

TYPES = ("a", "b", "c", "seq[a]", "pair[a,b]", "seq[seq[b]]", "pair[a, b]", "?x", "seq[", "")


def nodes(whole: Plan) -> list[Plan]:
    if isinstance(whole, Given):
        return [whole]
    parts = (*whole.args, *whole.slots) if isinstance(whole, Apply) else (whole.body, whole.source)
    return [whole, *(node for part in parts for node in nodes(part))]


def spoiled(rng: Random, whole: Plan, modules: list[Module]) -> Plan:
    """The plan with one node changed, which may leave it well-typed."""
    if isinstance(whole, Given) or rng.random() < 0.4:
        if isinstance(whole, Given):
            return rng.choice((Given(rng.choice(TYPES), whole.position), Given(whole.type_id, rng.randint(-2, 4)),
                               Given(whole.type_id)))
        if isinstance(whole, Map):
            return replace(whole, element=rng.choice(TYPES))
        return rng.choice((
            replace(whole, module=rng.choice(modules)), replace(whole, args=whole.args[1:]), replace(whole, slots=()),
            replace(whole, args=(*whole.args, Given("a"))), replace(whole, binding=whole.binding * 2),
            replace(whole, binding=tuple((name, rng.choice(TYPES)) for name, _ in whole.binding)),
            replace(whole, binding=whole.binding[::-1]), replace(whole, binding=(*whole.binding, ("w", "a"))),
            replace(whole, module=declared(whole.module.manifest.contract))))
    if isinstance(whole, Map):
        return replace(whole, **({"body": spoiled(rng, whole.body, modules)} if rng.random() < 0.5
                                 else {"source": spoiled(rng, whole.source, modules)}))
    field = "slots" if whole.slots and rng.random() < 0.6 else "args"
    parts = list(getattr(whole, field))
    if not parts:
        return replace(whole, module=rng.choice(modules))
    place = rng.randrange(len(parts))
    parts[place] = spoiled(rng, parts[place], modules)
    return replace(whole, **{field: tuple(parts)})


def checked(modules: list[Module], available: tuple[TypeId, ...], whole: Plan) -> TypeId | None:
    """What the recursive check says. It fails on a map over what is no type, which does not fit either."""
    try:
        return checking_reference.infer(modules, available, whole)
    except ValueError:
        return None


@pytest.mark.parametrize(("polymorphic", "slotted", "seed"), [(0.0, 0.0, 1), (0.3, 0.4, 2), (0.8, 0.3, 3)])
def test_plans_make_the_type_that_the_recursive_check_finds(polymorphic: float, slotted: float, seed: int) -> None:
    rng, fits, broken = Random(seed), 0, 0
    for _ in range(500):
        modules = random_library(rng, polymorphic, slotted)
        available, goal, required = random_request(rng, modules)
        found = plan(modules, available, goal, 4, required)
        if found is None:
            continue
        assert infer(modules, available, found) == goal
        for _ in range(8):
            changed = spoiled(rng, found, modules)
            made = infer(modules, available, changed)
            assert made == checked(modules, available, changed), (changed, available)
            fits += made is not None
            broken += made is None
    assert fits > 60 and broken > 200


def test_a_shared_part_is_checked_for_each_list_that_it_starts_from() -> None:
    double = declared(Contract(("a", "a"), "a"), "double")
    shared: Plan = Given("a")
    for _ in range(60):
        # Two to the sixtieth paths lead to the input.
        shared = Apply(double, (shared, shared))
    assert infer([double], ("a",), shared) == "a"
    assert infer([double], ("b",), shared) is None
    assert infer([double], ("seq[a]",), Map("a", shared, Given("seq[a]"))) == "seq[a]"


def test_types_may_nest_and_repeat_within_a_plan() -> None:
    wrap, available = declared(Contract(("?x",), "box[?x]"), "wrap"), ("a",)
    whole, made = Given("a"), "a"
    for _ in range(12):
        whole, made = Apply(wrap, (whole,), (), (("x", made),)), f"box[{made}]"
    assert infer([wrap], available, whole) == made


def shared_plan(rng: Random, module: Module) -> Plan:
    """A plan whose nodes take any that were made before, and so often the same."""
    made: list[Plan] = [Given("a"), Given("b", 1), Given("a", rng.randint(0, 2))]
    for _ in range(rng.randint(0, 25)):
        if rng.random() < 0.3:
            made.append(Map("a", rng.choice(made), rng.choice(made)))
        else:
            made.append(Apply(module, tuple(rng.choices(made, k=rng.randint(0, 3))), tuple(rng.choices(made, k=rng.randint(0, 2)))))
    return made[-1]


def test_a_plan_is_walked_as_the_one_written_in_python_walks_it() -> None:
    rng, module, available = Random(9), declared(Contract(("a",), "b")), ("a", "b", "a")
    for _ in range(400):
        whole = shared_plan(rng, module)
        assert list(map(id, plan_postorder(whole))) == list(map(id, plan_terms.plan_postorder(whole)))
        assert uses(whole, available) == plan_terms.uses(whole, available)


def test_a_deep_plan_is_walked_and_a_cyclic_one_refused() -> None:
    module = declared(Contract(("a",), "a"))
    whole: Plan = Given("a")
    for _ in range(20_000):
        whole = Apply(module, (whole, whole))
    order = plan_postorder(whole)
    assert len(order) == 20_001 and order[0] == Given("a") and order[-1] is whole
    assert uses(whole, ("b", "a")) == {1}
    inner = Apply(module, (Given("a"),))
    object.__setattr__(inner, "args", (Apply(module, (inner,)),))
    with pytest.raises(ValueError, match="cyclic explicit plan"):
        plan_postorder(inner)
