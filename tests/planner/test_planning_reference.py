"""The search in Python by which the kernel's planner is tested, step by step."""

import itertools
from dataclasses import dataclass, field
from typing import Any, Callable

import pytest

from nca.abi import Calls, Contract, Manifest, unify
from nca.planner import Apply, Given
from nca.router import infer
from reference import index_reference, planning_reference as planner
from reference.index_reference import ProducerIndex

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


def test_free_bindings_retry_after_failed_closure(monkeypatch: pytest.MonkeyPatch) -> None:
    expert = fn("forget", ["box[?a]"], INT, lambda value: value)
    index = ProducerIndex([expert])
    monkeypatch.setattr(planner, "renamed",
                        lambda contract, binding: ({"a": "?fresh"}, contract.inputs, contract.output))
    def solutions(*args: Any) -> Any:
        solved = (("fresh", TEXT),)
        yield (Given("bad"),), solved
        yield (Given("good"),), solved
    monkeypatch.setattr(planner, "_solve_inputs", solutions)
    monkeypatch.setattr(planner, "_close",
                        lambda index, limit, node, binding, memo: None if node.type_id == "bad" else node)
    assert planner.free_bindings(index, (), expert, (), 3) == [(("a", TEXT),)]


def test_nested_pattern_prunes_only_unfillable_ground_slots() -> None:
    nested = Fn(Manifest("nested", "1.0.0", Contract(
        ("seq[?b]",), "seq[?b]", (((TEXT,), "missing.v1"),), ((0,),)),
        calls=(Calls(1, 0),)), lambda *args: None)
    provider = fn("provider", [TEXT], "missing.v1", lambda value: value)
    pattern = "seq[?x]"
    for modules, expected in (([nested], False), ([nested, provider], True)):
        index = ProducerIndex(modules)
        solutions = planner._solutions(index, index.size, (f"seq[{INT}]",), pattern,
                                       (), 3, index.memo(index.size))
        assert any(isinstance(partial, planner._Open) and partial.module is nested
                   for partial, _ in solutions) is expected


def test_nested_slot_grounded_by_output_unification() -> None:
    nested = Fn(Manifest("nested", "1.0.0", Contract(
        ("seq[?c]",), "pair[?a,?b]", ((("?a",), "missing.v1"),), ((0,),)),
        calls=(Calls(1, 0),)), lambda *args: None)
    provider = fn("provider", [INT], "missing.v1", lambda value: value)
    pattern = f"pair[{INT},?x]"
    for modules, expected in (([nested], False), ([nested, provider], True)):
        index = ProducerIndex(modules)
        answers = planner._solutions(index, index.size, (f"seq[{TEXT}]",), pattern,
                                     (), 3, index.memo(index.size))
        assert any(isinstance(partial, planner._Open) and partial.module is nested
                   for partial, _ in answers) is expected
    unresolved = Fn(Manifest("unresolved", "1.0.0", Contract(
        ("seq[?c]",), "pair[?a,?b]", ((("?b",), "missing.v1"),)),
        calls=(Calls(1, 0),)), lambda *args: None)
    index = ProducerIndex([unresolved])
    answers = planner._solutions(index, index.size, (f"seq[{TEXT}]",), pattern,
                                 (), 3, index.memo(index.size))
    assert any(isinstance(partial, planner._Open) and partial.module is unresolved
               for partial, _ in answers)


def test_resolved_slot_follows_variable_aliases() -> None:
    nested = Fn(Manifest("nested-alias", "1.0.0", Contract(
        (), "pair[?a,?b]", ((("?a",), "missing.v1"),)), calls=(Calls(1, 0),)),
        lambda: None)
    renaming = {"a": "?a:100"}
    index = ProducerIndex([nested])
    memo = index.memo(index.size)
    assert planner._resolved_slots_possible(index, index.size, nested, renaming, (), 3, memo)
    aliased = unify("?a:100", "?link")
    assert aliased is not None and planner._resolved_slots_possible(index, index.size, nested, renaming, aliased, 3, memo)
    alias = unify("?link", INT, aliased)
    assert alias is not None
    assert not planner._resolved_slots_possible(index, index.size, nested, renaming, alias, 3, memo)
    provider = fn("provider", [INT], "missing.v1", lambda value: value)
    index = ProducerIndex([nested, provider])
    assert planner._resolved_slots_possible(index, index.size, nested, renaming, alias, 3,
                                            index.memo(index.size))


def test_pattern_search_at_one_depth_keeps_zero_input_producers() -> None:
    needs = fn("needs", [TEXT], INT, lambda value: 1)
    seed = fn("seed", [], INT, lambda: 2)
    index = ProducerIndex([needs, seed])
    memo = index.memo(index.size)
    results = list(planner._solutions(index, index.size, (), "?goal", (), 1, memo))
    closed = [planner._close(index, index.size, partial, binding, memo)
              for partial, binding in results]
    assert closed == [Apply(seed, ())]
    available = list(planner._solutions(index, index.size, (TEXT,), "?goal", (), 1, memo))
    assert any(partial == Given(TEXT) for partial, _ in available)


def test_single_pattern_input_preserves_answers_and_order() -> None:
    seed = fn("seed", [], INT, lambda: 1)
    index = ProducerIndex([seed])
    memo = index.memo(index.size)
    answers = list(planner._solve_inputs(index, index.size, (TEXT,), ("?x",), (), 2, memo))
    closed = [(planner._close(index, index.size, args[0], binding, memo),
               planner.bound("?x", binding))
              for args, binding in answers]
    assert closed == [(Given(TEXT), TEXT), (Apply(seed, ()), INT)]
    assert list(planner._solve_inputs(index, index.size, (), ("?x",), (), 1, memo)) == []


def test_pattern_sequence_at_one_depth_needs_no_map_candidates(monkeypatch: pytest.MonkeyPatch) -> None:
    seed = fn("seed-sequence", [], f"seq[{INT}]", lambda: [])
    index = ProducerIndex([seed])
    memo = index.memo(index.size)

    def unexpected(*args: Any) -> Any:
        raise AssertionError("a map cannot be planned at depth one")

    monkeypatch.setattr(index, "element_candidates", unexpected)
    results = list(planner._solutions(index, index.size, (f"seq[{TEXT}]",),
                                      "seq[?element]", (), 1, memo))
    closed = [planner._close(index, index.size, partial, binding, memo)
              for partial, binding in results]
    assert closed == [Given(f"seq[{TEXT}]"), Apply(seed, ())]


def test_pattern_helpers_stop_at_nonpositive_depth() -> None:
    loop = fn("loop", ["?a"], "seq[?a]", lambda value: [value])
    index = ProducerIndex([loop])
    memo = index.memo(index.size)
    assert planner._plan(index, index.size, (INT,), f"seq[{INT}]", -1) is None
    assert list(planner._solutions(index, index.size, (INT,), "?goal", (), -1, memo)) == []
    assert planner.map_candidates(index, (), 0) == []


def test_generated_variable_cannot_collide_with_user_name(monkeypatch: pytest.MonkeyPatch) -> None:
    producer = fn("nested", [], "box[seq[?a]]", lambda: None)
    index = ProducerIndex([producer])
    index.reachable((), index.size)
    monkeypatch.setattr(index_reference, "_fresh", itertools.count(0))
    assert index.may_derive((), "box[?a_0]", index.size)

    producer = fn("wrap", ["?a"], "box[seq[?a]]", lambda value: value)
    index = ProducerIndex([producer])
    monkeypatch.setattr(index, "pattern_candidates", lambda *args: [0])
    monkeypatch.setattr(index_reference, "_fresh", itertools.count(0))
    memo = index.memo(index.size)
    partial, solved = next(planner._solutions(index, index.size, (INT,), "box[?a_0]", (), 3, memo))
    result = planner._close(index, index.size, partial, solved, memo)
    assert result is not None and infer([producer], (INT,), result) == f"box[seq[{INT}]]"
