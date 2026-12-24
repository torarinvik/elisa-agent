import itertools
import re
from dataclasses import dataclass, field
from typing import Any, Callable

import numpy as np
import pytest

from nca.abi import (Binding, Contract, Manifest, applied_type, canonical_type, elem_type, seq_type, substitute,
                     type_parts, unify)
from nca.planner import Apply, Given, Map
from nca.router import Router, infer, sign_test


@dataclass
class Fn:
    manifest: Manifest
    fn: Callable[..., Any] | None = field(repr=False, default=None)

    def invoke(self, *inputs: Any) -> Any:
        assert self.fn is not None
        return self.fn(*inputs)


def fn(module_id: str, inputs: list[str], output: str) -> Fn:
    return Fn(Manifest(module_id, "1.0.0", Contract(tuple(inputs), output)))


A, B, C = "a.v1", "b.v1", "c.v1"


def test_infer_accepts_exactly_well_typed_plans() -> None:
    ab, bc = fn("ab", [A], B), fn("bc", [B], C)
    modules = [ab, bc]
    good = Apply(bc, (Apply(ab, (Given(A),)),))
    assert infer(modules, (A,), good) == C
    assert infer(modules, (B,), good) is None                     # input unavailable
    assert infer([bc], (A,), good) is None                       # module not installed
    assert infer(modules, (A,), Apply(bc, (Given(A),))) is None  # edge type mismatch
    split = fn("split", [A], "seq[a.v1]")
    mapped = Map(A, Apply(ab, (Given(A),)), Apply(split, (Given(A),)))
    assert infer([ab, split], (A,), mapped) == "seq[b.v1]"
    assert infer([ab, split], (A,), Map(B, Given(B), Apply(split, (Given(A),)))) is None


def test_upgrade_is_local_and_reversible() -> None:
    via_b, direct = fn("via-b", [B], C), fn("direct", [A], C)
    ab = fn("ab", [A], B)
    modules = [ab, via_b, direct, fn("other", [A], "d.v1")]
    router = Router()
    before = {g: router.route(modules, (A,), g) for g in (C, "d.v1")}
    assert before[C].module is via_b

    candidate = Apply(direct, (Given(A),))
    previous = router.upgrade(modules, (A,), C, candidate)
    assert router.route(modules, (A,), C) == candidate
    assert router.route(modules, (A,), "d.v1") == before["d.v1"]

    router.rollback(C, previous)
    assert {g: router.route(modules, (A,), g) for g in (C, "d.v1")} == before

    with pytest.raises(ValueError):
        router.upgrade(modules, (A,), C, Apply(ab, (Given(A),)))


def test_sign_test() -> None:
    current = [True] * 80 + [False] * 20
    better = [True] * 80 + [True] * 15 + [False] * 5
    accept, p = sign_test(current, better)
    assert accept and p == pytest.approx(0.5**15)
    accept, _ = sign_test(better, current)
    assert not accept
    assert sign_test(current, current) == (False, 1.0)


def random_type(rng: np.random.Generator, depth: int) -> str:
    if depth == 0 or rng.random() < 0.3:
        return f"?v{rng.integers(3)}" if rng.random() < 0.3 else f"ns.c{rng.integers(3)}.v1"
    name = "seq" if rng.random() < 0.4 else f"ns.k{rng.integers(3)}.v2"
    return f"{name}[{','.join(random_type(rng, depth - 1) for _ in range(int(rng.integers(1, 3))))}]"


def test_types_are_made_of_their_parts_and_substitution_commutes_with_seq() -> None:
    """A type is its constructor applied to its arguments, and substitution commutes with
    the sequence former (the premise of Theorem 1.2)."""
    rng = np.random.default_rng(0)
    for _ in range(500):
        text = random_type(rng, 4)
        assert applied_type(*type_parts(text)) == text
        assert canonical_type(text) == text
        assert elem_type(seq_type(text)) == text
        binding = tuple((f"v{i}", random_type(rng, 2)) for i in range(3))
        bound, sequence = substitute((text, seq_type(text)), binding)
        assert sequence == seq_type(bound)


def test_malformed_and_noncanonical_types_are_rejected() -> None:
    deepest = "seq[" * 256 + "a" + "]" * 256
    assert canonical_type(deepest) == deepest
    for bad in ("", "seq[", "seq[]", "a]", "a b", "seq[a]]", "pair[a,]", "[a]", "a$", " a", "a\n", "pair[a, b]",
                "pair[a\u2003,b]", f"seq[{deepest}]", "seq[" * 100000 + "a" + "]" * 100000):
        with pytest.raises(ValueError):
            type_parts(bad)
        with pytest.raises(ValueError):
            canonical_type(bad)
    with pytest.raises(ValueError, match="canonical"):
        Contract(("pair[a.v1, b.v1]",), C)
    assert Contract(("seq[?a]",), "length.v1").free == {"a"}


def test_contracts_become_the_instances_that_a_goal_asks_for() -> None:
    contract = Contract(("seq[?b]",), "pair[?a,?b]", ((("?b", "k"), "seq[?a]"),))
    binding = contract.producing("pair[seq[x],y]")
    assert binding == (("a", "seq[x]"), ("b", "y"))
    assert contract.instance(binding) == Contract(("seq[y]",), "pair[seq[x],y]", ((("y", "k"), "seq[seq[x]]"),))
    assert contract.instance((("a", "?b"),)) == Contract(("seq[?b]",), "pair[?b,?b]", ((("?b", "k"), "seq[?b]"),))
    assert contract.producing("pair[x]") is None and Contract((), "pair[?a,?a]").producing("pair[x,y]") is None
    assert Contract((), "k").producing("k") == ()
    assert applied_type("pair", "x", "?a") == "pair[x,?a]" and elem_type("seq[x,y]") is None
    with pytest.raises(ValueError, match="malformed"):
        applied_type("pair", "x", "y z")


NAMES = ("a", "b", "c")
CONSTANTS = ("k0", "k1")
GROUND = (*CONSTANTS, *(f"box[{t}]" for t in CONSTANTS), *(f"pair[{s},{t}]" for s in CONSTANTS for t in CONSTANTS))


def small_type(rng: np.random.Generator, depth: int, leaf: float, variable: float) -> str:
    if depth == 0 or rng.random() < leaf:
        return f"?{rng.choice(NAMES)}" if rng.random() < variable else CONSTANTS[int(rng.integers(2))]
    if rng.random() < 0.5:
        return f"box[{small_type(rng, depth - 1, leaf, variable)}]"
    return f"pair[{small_type(rng, depth - 1, leaf, variable)},{small_type(rng, depth - 1, leaf, variable)}]"


def written(text: str, tau: dict[str, str]) -> str:
    """The type with its variables, whose names have one letter, replaced as plain text."""
    return re.sub(r"\?(\w)", lambda name: tau[name[1]], text)


def factored(equations: list[tuple[str, str]], binding: Binding | None) -> bool:
    """Checks what unifying the equations gave against every unifier over ``GROUND``, and tells whether there is any."""
    unifiers = [tau for values in itertools.product(GROUND, repeat=3)
                if all(written(left, tau := dict(zip(NAMES, values))) == written(right, tau) for left, right in equations)]
    if binding is None:
        assert not unifiers
        return False
    assert all(len(set(substitute(equation, binding))) == 1 for equation in equations)
    bound = substitute([f"?{name}" for name in NAMES], binding)
    assert all(written(value, tau) == tau[name] for tau in unifiers for name, value in zip(NAMES, bound))
    return bool(unifiers)


def test_unify_returns_most_general_unifiers() -> None:
    """Whenever a substitution unifies two types, ``unify`` succeeds and returns
    a unifier ``σ`` with ``τ = τ ∘ σ`` for every unifier ``τ`` (Theorem 2.7).
    Unifiers ``τ`` are enumerated over ground types of depth at most 1."""
    rng = np.random.default_rng(5)
    unified = some = 0
    for _ in range(300):
        left, right = (small_type(rng, 3, 0.35, 0.5) for _ in range(2))
        binding = unify(left, right)
        unified += binding is not None
        some += factored([(left, right)], binding)
    assert unified > 50 and some > 30


def test_sequential_unification_is_most_general() -> None:
    """Unifying equations one at a time, threading the binding as pattern
    search does, succeeds whenever the whole list has a unifier and returns a
    most general one (Theorem 2.8)."""
    rng = np.random.default_rng(6)
    solved = some = 0
    for _ in range(1200):
        equations = [(small_type(rng, 2, 0.4, 0.6), small_type(rng, 2, 0.4, 0.6)) for _ in range(int(rng.integers(2, 4)))]
        binding: Binding | None = ()
        for left, right in equations:
            binding = None if binding is None else unify(left, right, binding)
        solved += binding is not None
        some += factored(equations, binding)
    assert solved > 70 and some > 30


def test_sign_test_wants_more_than_its_level_and_pairs() -> None:
    assert sign_test([False] * 4, [True] * 4, alpha=0.0625) == (False, 0.0625)
    assert sign_test([], []) == (False, 1.0)
    with pytest.raises(ValueError, match="equal lengths"):
        sign_test([False], [])
