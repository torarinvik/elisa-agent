"""Questions to an oracle and the steps of witnesses, native against the Python that did it before (§20.22)."""

from __future__ import annotations

import random
from collections.abc import Generator, Iterator
from typing import Any

import pytest
from reference import suggesting
from repeated import growth

from nca import native
from nca.abi import Contract, Manifest
from nca.learning import witness
from nca.learning.witness import Decomposition, Example, Need, Progress, QuerySession, Request, Specification

pytestmark = pytest.mark.skipif(native.load("searches") is None, reason="needs the native searches kernel")
DECLARED = (Contract(("?x", "seq[?x]"), "b", (((), "?x"), (("a", "?y"), "seq[?y]"))), Contract(("a",), "?x"), Contract((), "b"),
            Contract(("pair[?x,?y]",), "pair[?y,?x]", ((("?x",), "?y"),), ((0,),)))
TYPES = ("a", "b", "seq[a]", "pair[a,b]")


def instance(source: random.Random, declared: Contract) -> Contract:
    """An instance of a contract, or now and then something that is none."""
    made = declared.instance(tuple((name, source.choice(TYPES)) for name in sorted(declared.variables)))
    kind = source.randrange(14)
    if kind == 0:
        return Contract((*made.inputs, "a"), made.output, made.slots)
    if kind == 1:
        return Contract(made.inputs, made.output, (*made.slots, ((), "a")))
    if kind == 2:
        return Contract(made.inputs[::-1], made.output, made.slots)
    if kind == 3:
        return Contract(made.inputs, made.output, made.slots)
    if kind == 4:
        return Contract(made.inputs, made.output, tuple(((*inputs, "a"), output) for inputs, output in made.slots), made.relevant)
    return made


class Walk:
    """A random witness, and everything that a walk through it does and asks."""

    def __init__(self, seed: int) -> None:
        self.source, self.log = random.Random(seed), list[object]()
        declared = self.source.choice(DECLARED)
        self.expert = instance(self.source, declared)
        self.target = Specification(Contract(tuple(self.source.choices(TYPES, k=2)), self.expert.output), (Example((1, 2), 3),))
        self.request = Request(self.target, self.expert)
        self.manifest = Manifest("sample.expert", "1", declared, effects=frozenset(), witness="sample.witness")
        self.plain = self.source.random() < .15

    def goals(self, wrong: float) -> Any:
        source, inputs = self.source, self.target.contract.inputs
        kind = source.random()
        if kind < wrong:
            return source.choice((None, "goal", Decomposition((), ()), Decomposition((self.target,) * 3, ())))
        slots = tuple(Specification(Contract(taken, output), (), frozenset({0}) if taken and source.random() < wrong else frozenset())
                      for taken, output in self.expert.slots)
        return Decomposition(tuple(Specification(Contract(inputs, typ), ()) for typ in self.expert.inputs), slots)

    def steps(self) -> Generator[Any, Any, None]:
        source = self.source
        for _ in range(source.randrange(6)):
            kind = source.random()
            if kind < .25:
                yield Progress()
            elif kind < .6:
                rows = tuple(tuple(source.randrange(3) for _ in range(2 if source.random() < .95 else 3)) for _ in range(source.randint(0 if kind < .27 else 1, 4)))
                self.log.append(("answers", (yield Need(rows))))
            elif kind < .63:
                raise KeyError("a witness fails")
            else:
                yield self.goals(.05)

    def resolve(self, name: str) -> Any:
        self.log.append(name)
        return lambda request: [self.goals(.05), Need(((1, 2),)), Progress()] if self.plain else self.steps()

    def oracle(self, inputs: tuple[int, ...]) -> int:
        self.log.append(inputs)
        if sum(inputs) == 6:
            raise LookupError("no answer")
        return sum(inputs)

    def run(self, natively: bool, quiet: bool) -> list[object]:
        module: Any = witness if natively else suggesting
        session = module.QuerySession(self.oracle, self.source.choice((0, 2, 4, 30))) if self.source.random() < .7 else None
        found: list[object] = []
        steps: Iterator[Any] = (module.decompositions if quiet else module.decomposition_steps)(self.manifest, self.request, session)
        for _ in range(40):
            try:
                found.append(next(steps))
            except StopIteration:
                found.append("end")
            except (ValueError, TypeError, LookupError) as error:
                found.append((type(error), str(error)))
            if session is not None:
                found.append((session.labels, session.reserved, session.answered))
        return [found, self.log]


@pytest.mark.parametrize("quiet", (False, True))
def test_a_witness_is_walked_as_the_reference_does(monkeypatch: pytest.MonkeyPatch, quiet: bool) -> None:
    ends = 0
    for seed in range(3000):
        found = []
        for natively in (True, False):
            walk = Walk(seed)
            monkeypatch.setattr(witness.loaders, "resolve", walk.resolve)
            found.append(walk.run(natively, quiet))
        assert found[0] == found[1], seed
        ends += any(isinstance(step, Decomposition) for step in found[0][0])
    assert ends > 500


def test_sessions_answer_as_the_reference_does() -> None:
    target, other = (Specification(Contract(("a", "b"), "a"), ()) for _ in range(2))
    for seed in range(1500):
        seen = []
        for kind in (QuerySession, suggesting.QuerySession):
            source, asked, found = random.Random(seed), list[object](), list[object]()

            def oracle(inputs: tuple[Any, ...], asked: list[object] = asked) -> Any:
                asked.append(inputs)
                if inputs[0] == 5:
                    raise KeyError("no answer")
                return inputs

            session: Any = kind(oracle, source.randrange(12), source.choice((None, target)))
            open_steps: list[Any] = []
            for _ in range(8):
                need = Need(tuple((source.choice((1, 1.0, True, "a", 5, float("nan"), (1, 2))) if source.random() < .8 else 2, source.randrange(2))
                                  for _ in range(source.randrange(5))))
                goal = target if source.random() < .9 else other
                kind_of_use = source.randrange(4)
                try:
                    if kind_of_use < 2:
                        found.append(session.ask(need, goal))
                    elif kind_of_use == 2:
                        open_steps.append(session.ask_steps(need, goal))
                    elif open_steps:
                        steps = open_steps[source.randrange(len(open_steps))]
                        found.append(next(steps, "end") if source.random() < .8 else steps.close())
                except KeyError as error:
                    found.append(str(error))
                found.append((session.labels, session.reserved))
            seen.append(repr((found, asked, session.answered)))
        assert seen[0] == seen[1], seed


def test_a_walk_let_go_gives_back_the_labels_it_holds(monkeypatch: pytest.MonkeyPatch) -> None:
    target = Specification(Contract(("a",), "b"), ())
    monkeypatch.setattr(witness.loaders, "resolve", lambda name: lambda request: iter([Need(((1,), (2,), (3,)))]))
    session = QuerySession(lambda inputs: inputs[0], 3)
    steps = witness.decomposition_steps(Manifest("sample", "1", target.contract, witness="sample"), Request(target, target.contract), session)
    assert next(steps) is None and (session.labels, session.reserved) == (1, 2)
    del steps
    assert (session.labels, session.reserved) == (1, 0)


@pytest.mark.parametrize("step", (
    "assert propose(modules, target, types=('a', 'b'), depth=4, expansions=200, execution_budget=9, fallback=lambda goal, fuel: None, "
    "queries=QuerySession(lambda inputs: inputs[0], 9), hints=lambda *_: [((1,), (2,))]) is not None",
    "failing()",
    "list(decomposition_steps(modules[0].manifest, Request(target, modules[0].manifest.contract), QuerySession(lambda inputs: inputs[0], 9)))",
    "session = QuerySession(lambda inputs: inputs[0], 90); session.ask(Need(tuple((n,) for n in range(50))), target)"))
def test_long_use_takes_no_more_memory(step: str) -> None:
    prepare = """
from nca.abi import Contract, Manifest
from nca.learning import witness
from nca.learning.witness import *
from nca.learning.witness import Need, Progress, QuerySession, decomposition_steps
class Expert:
    def __init__(self, name, contract, answer, witness=None):
        self.manifest = Manifest(name, '1', contract, effects=frozenset(), witness=witness, witness_queries=witness is not None)
        self.invoke = answer
target = Specification(Contract(('a',), 'b'), (Example((1,), 3), Example((2,), 4)))
modules = (Expert('next', Contract(('b',), 'b'), lambda value: value + 1, 'less'), Expert('first', Contract(('a',), 'b'), lambda value: value + 1))
def steps(request):
    yield Progress()
    yield Need(((5,), (6,)))
    yield Decomposition((Specification(Contract(('a',), 'b'), tuple(Example(e.inputs, e.output - 1) for e in request.target.examples)),), ())
witness.loaders.resolve = lambda name: steps
def failing():
    try:
        propose(modules, target, types=('a', 'b'), depth=4, expansions=200, execution_budget=9, fallback=lambda goal, fuel: 1 / 0)
        assert False
    except ZeroDivisionError:
        pass
"""
    if step == "failing()":
        prepare = prepare.replace("e.output - 1", "e.output - 9")
    assert growth(prepare, step, 100, 3000) < .15
