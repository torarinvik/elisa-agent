"""Plans in the words of the episodes kernel, read back here without the planner's own decoder."""

from array import array
from collections.abc import Sequence
from dataclasses import dataclass
from random import Random
from re import findall

import pytest

from nca import native
from nca.abi import Contract, Manifest, Module, TypeId, variables_of
from nca.planner import Apply, Given, Map, MapPlanner, Plan, UnsupportedContract
from reference import planning_reference

pytestmark = pytest.mark.skipif(native.load("planner") is None, reason="native planner disabled")

TYPES = ("a", "b", "c", "box[a]", "box[b]", "seq[a]", "seq[b]", "seq[c]", "pair[a,b]", "box[seq[a]]")
PATTERNS = ("a", "b", "c", "box[?x]", "?x", "seq[?x]", "pair[?x,?y]", "pair[?y,?x]", "box[a]", "seq[b]")


@dataclass
class Declaration:
    manifest: Manifest

    def invoke(self) -> None:
        raise AssertionError("planning cannot execute an expert")


def packed(planner: MapPlanner, requests: Sequence[tuple[Sequence[TypeId], TypeId, int]],
           ) -> tuple[array[int], array[int]]:
    givens, bounds = array("q"), array("q")
    for available, goal, depth in requests:
        givens.extend(map(planner.type_handle, available))
        bounds.extend((len(givens), planner.type_handle(goal), depth))
    return givens, bounds


def decoded(planner: MapPlanner, modules: Sequence[Module], words: Sequence[int]) -> Plan | None:
    """The plan of a row, with the constructors' names from the words of the registered types."""
    names = {number: name for kind in TYPES for number, name in zip(planner.type_tokens(kind), findall("[a-z]+", kind))}
    arities, built, place = planner.contract_columns()[0], list[Plan](), 0

    def term() -> TypeId:
        nonlocal place
        constructor = words[place]
        place += 1
        parts = [term() for _ in range(arities[constructor])]
        return names[constructor] + (f"[{','.join(parts)}]" if parts else "")

    def counted() -> TypeId:
        nonlocal place
        place += 1
        stop = place + words[place - 1]
        kind = term()
        assert place == stop
        return kind

    while place < len(words):
        origin, count = words[place], words[place + 1]
        place += 2
        if origin == -1:
            built.append(Given(counted()))
        elif origin == -2:
            element = counted()
            built.append(Map(element, built[words[place]], built[words[place + 1]]))
        else:
            variables = sorted(modules[origin].manifest.contract.variables)
            binding = tuple((name, counted()) for name in variables)
            built.append(Apply(modules[origin], tuple(built[k] for k in words[place:place + count]), binding=binding))
        place += count
    return built[-1] if built else None


def random_modules(rng: Random) -> list[Module]:
    modules: list[Module] = []
    for number in range(rng.randint(1, 5)):
        inputs = tuple(rng.choice(PATTERNS) for _ in range(rng.choice((0, 1, 1, 2))))
        bound = frozenset().union(*map(variables_of, inputs))
        output = rng.choice([pattern for pattern in PATTERNS if variables_of(pattern) <= bound])
        modules.append(Declaration(Manifest(f"m{number}", "1", Contract(inputs, output))))
    return modules


def test_rows_are_the_plans_of_the_reference_search() -> None:
    rng, found = Random(61), 0
    for _ in range(400):
        modules = random_modules(rng)
        planner, index = MapPlanner(modules, TYPES), planning_reference.ProducerIndex(modules)
        for _ in range(2):
            requests = [(rng.sample(TYPES, rng.randint(0, 2)), rng.choice(TYPES), rng.randint(1, 4))
                        for _ in range(rng.randint(1, 3))]
            words = planner.run(*packed(planner, requests))
            rows = [planner.witness(row) for row in range(len(requests))]
            assert [word for row in rows for word in row] == list(words)
            for row, (available, goal, depth) in enumerate(requests):
                route = planning_reference._shallow(index, len(modules), tuple(available), goal, depth)
                assert planner.result(row) == route == decoded(planner, modules, rows[row])
                found += route is not None
    assert found > 200


def test_a_row_outlives_later_batches_and_refusals_leave_nothing_to_read() -> None:
    modules = [Declaration(Manifest("unwrap", "1", Contract(("box[?x]",), "?x"))),
               Declaration(Manifest("join", "1", Contract(("a", "a"), "b")))]
    planner = MapPlanner(modules, TYPES)
    with pytest.raises(RuntimeError):
        planner.witness(0)
    planner.run(*packed(planner, [(["box[a]"], "a", 2), (["a"], "c", 2)]))
    row, words = planner.witness(0), list(planner.witness(0))
    assert not planner.witness(1) and planner.result(1) is None
    for wrong in (-1, 2):
        with pytest.raises(IndexError):
            planner.witness(wrong)
    planner.run(*packed(planner, [(["box[b]"], "b", 2)]))
    assert list(row) == words != list(planner.witness(0))
    # The words name an input by its type, so they cannot tell the second of two.
    with pytest.raises(UnsupportedContract):
        planner.run(*packed(planner, [(["a", "a"], "b", 2)]))
    with pytest.raises(RuntimeError):
        planner.witness(0)
    for givens, bounds in (([], [0]), ([], [1, 0, 1]), ([10**6], [1, 0, 1]), ([], [0, -1, 1])):
        with pytest.raises(RuntimeError):
            planner.run(array("q", givens), array("q", bounds))


def test_types_are_registered_without_variables_and_with_known_constructors() -> None:
    planner = MapPlanner([], TYPES)
    assert list(planner.ground_tokens("pair[seq[a],b]")) == [
        planner.type_tokens("pair[a,b]")[0], *planner.type_tokens("seq[a]"), *planner.type_tokens("b")]
    for _ in range(2):
        with pytest.raises(KeyError):
            planner.ground_tokens("unknown[a]")
    for wrong in ("?x", "pair[a, b]", "a\nb", "", "seq[a"):
        with pytest.raises(ValueError):
            MapPlanner([], [wrong])
