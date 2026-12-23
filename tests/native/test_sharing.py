"""Native budget sharing, behaviour tables and learner ranking against their Python references, call by call."""

import random
from collections.abc import Callable, Sequence
from typing import Any

import pytest
from reference import hypotheses as reference
from reference import portfolio as portfolio_reference
from reference.learning import rounds as rounds_reference

from nca import native
from nca.abi import Contract, Manifest, Module
from nca.learning import behaviour_table, product_version_space, rounds, version_space
from nca.learning.portfolio import Portfolio
from nca.learning.rounds import Attempt, doubling_rounds
from nca.runtime import BudgetExceeded, UnresolvedRequest

pytestmark = pytest.mark.skipif(native.load("searches") is None, reason="needs the native searches kernel")
CONTRACT = Contract(("input",), "output")


def guarded(run: Callable[[], object]) -> object:
    try:
        return run()
    except (ValueError, LookupError, BudgetExceeded, UnresolvedRequest) as error:
        return type(error), str(error)


def attempt(source: random.Random, name: object, log: list[object]) -> Attempt[object]:
    """One that reaches its goal at a cost, stops for good, never ends, or reports what cannot be."""
    cost, dies, spent = source.randrange(60), source.randrange(60), [0]
    kind = source.choice(("done", "dies", "both", "never", "never", "lies" if source.random() < .1 else "dies"))

    def go(limit: int) -> tuple[object | None, int]:
        log.append((name, limit))
        if kind in ("done", "both") and limit >= cost:
            spent[0] = max(spent[0], cost)
            return name, spent[0]
        if kind == "lies" and limit > dies:
            return None, source.choice((limit + 1, -1, 1 << 80))
        spent[0] = max(spent[0], dies) if kind in ("dies", "both") and limit > dies else limit
        return None, spent[0]
    return go


def shared(module: Any, seed: int) -> list[object]:
    source, log = random.Random(seed), []  # type: ignore[var-annotated]
    budget = source.choice((0, 1, 7, source.randrange(500)))
    goals = [module.first_of([attempt(source, (goal, one), log) for one in range(source.randrange(5))])
             if source.random() < .4 else attempt(source, goal, log) for goal in range(source.randrange(6))]
    log.append(guarded(lambda: module.doubling_rounds(goals, budget)))
    joined = module.first_of([attempt(source, one, log) for one in range(source.randrange(5))])
    for allowed in [source.randrange(-3, 400) for _ in range(5)]:
        log.append(guarded(lambda allowed=allowed: joined(allowed)))
    return log


def test_attempts_are_asked_as_the_reference_asks_them() -> None:
    for seed in range(1500):
        assert shared(rounds, seed) == shared(rounds_reference, seed), seed


def test_a_budget_beyond_the_kernels_numbers_is_as_good_as_none() -> None:
    assert doubling_rounds([lambda limit: ("done", 9) if limit >= 9 else (None, limit)], 1 << 90) == (["done"], 9)


def tabled(module: Any, seed: int) -> list[object]:
    source, log = random.Random(seed), []  # type: ignore[var-annotated]
    values = (0, 1, "a", (1, 2), None)
    log.append(guarded(lambda: module.budget_shares([source.randrange(10 ** source.randrange(1, 7)) for _ in range(source.randrange(9))],
                                             source.randrange(10 ** source.randrange(1, 15)))))
    table = module.BehaviourTable(range(source.randint(1, 4)), lambda value: value)
    for hypothesis in range(source.randrange(20)):
        outputs = source.choices(values[:3], k=len(table.pool) + (source.random() < .03))
        log.append(guarded(lambda outputs=outputs, hypothesis=hypothesis: table.add(("one", hypothesis), outputs)))
    log += [table.hypotheses, table.vectors]

    def run(hypothesis: object, item: object) -> object:
        log.append((hypothesis, item))
        return values[random.Random(f"{hypothesis}{item}").randrange(3)]
    for _ in range(3):
        log.append(table.narrow([(item, source.choice(values[:3])) for item in range(source.randrange(7))], run))
    return log


def test_tables_and_shares_match_the_reference() -> None:
    for seed in range(1000):
        assert tabled(behaviour_table, seed) == tabled(reference, seed), seed


def spaces(module: Any, product: Any, seed: int) -> list[object]:
    """What version spaces of made-up predictors, which may refuse, keep, answer and ask, and how often they were asked."""
    source, log = random.Random(seed), []  # type: ignore[var-annotated]
    answers = (0, False, 1.0, "a", [1])

    def predictor(name: object, kinds: int) -> Callable[[int], object]:
        def predict(given: int) -> object:
            chance = random.Random(f"{name}{given}").random()
            if refuses and chance > .93:
                raise (UnresolvedRequest if chance > .95 else LookupError)("not this one")
            return answers[given % 5] if chance < .8 else answers[int(chance * 97) % kinds]
        return predict

    def tell(space: Any, extra: Any) -> None:
        log.extend([[families.index(one) for one in extra(space)], space.hypothesis_count, space.fit_evaluations])
        for given in range(8):
            log.append(guarded(lambda given=given: (repr(space.predict(given)), space.prediction_evaluations)))
        asked = source.sample(range(8), source.randrange(5))
        log.append((guarded(lambda: space.choose_disagreement(asked, max_inputs=4)), space.prediction_evaluations))

    refuses = source.random() < .4
    families = [predictor(name, source.randint(1, 5)) for name in range(source.randint(1, 9))]
    cuts = sorted(source.sample(range(1, len(families)), min(source.randrange(3), len(families) - 1)))
    factors = [families[start:end] for start, end in zip([0, *cuts], [*cuts, len(families)], strict=True)]
    for _ in range(3):
        cases = [(given, answers[given % 5]) for given in source.choices(range(8), k=source.randint(0, 3))]
        joint = [(given, (answer,) * len(factors)) for given, answer in cases]
        plain = guarded(lambda cases=cases: module.VersionSpace(families, cases, max_candidates=source.choice((8, 9))))
        many = guarded(lambda joint=joint: product.ProductVersionSpace(factors, joint, max_candidates=100))
        for space, parts in ((plain, lambda one: one.hypotheses), (many, lambda one: [part for factor in one.factors for part in factor])):
            if isinstance(space, tuple):
                log.append(space)
            else:
                tell(space, parts)
                log.append(guarded(lambda space=space: space.refine(cases if space is plain else joint).fit_evaluations))
    return log


def test_version_spaces_keep_answer_and_ask_what_the_reference_does() -> None:
    for seed in range(1000):
        assert spaces(version_space, product_version_space, seed) == spaces(reference, reference, seed), seed


class Answers:
    def __init__(self, answer: Callable[[Any], Any]) -> None:
        self.answer, self.manifest = answer, Manifest("sample.answers", "1", CONTRACT, effects=frozenset())

    def invoke(self, value: Any, _: Any = None) -> Any:
        return self.answer(value)


def names_ranked(chosen: Portfolio, contract: Contract, keys: Sequence[Any], labels: Sequence[Any]) -> list[str]:
    """The learners in the order in which they are offered, each of which is then refitted."""
    for build in chosen.ranked(contract, keys, labels).builders:
        build()
    return chosen.tried


def ranked(ranking: Callable[..., list[str]], seed: int) -> list[object]:
    source, log = random.Random(seed), []  # type: ignore[var-annotated]

    def learner(name: int) -> Callable[[Contract, Sequence[Any], Sequence[Any]], Module | None]:
        rate, exhausted = source.random(), source.random() < .03
        refuses, learns = source.random() < .2, source.random() < .8

        def learn(contract: Contract, keys: Sequence[Any], labels: Sequence[Any]) -> Module | None:
            log.append((name, tuple(keys), tuple(labels)))

            def answer(value: Any) -> Any:
                log.append((name, value))
                chance = random.Random(f"{name}{value}").random()
                if exhausted and chance > .9:
                    raise BudgetExceeded("over")
                if refuses and chance > .5:
                    raise UnresolvedRequest("not this one")
                return value + 1 if chance < rate else -1
            return Answers(answer) if learns else None
        return learn
    chosen = Portfolio([(str(name), learner(name)) for name in range(source.randint(1, 6))])
    keys: Sequence[Any] = range(source.randrange(40))
    labels = [key + 1 for key in keys]
    contract = CONTRACT if source.random() < .5 else Contract(("left", "right"), "output")
    if contract is not CONTRACT:
        keys = [source.choice((tuple, list))((key, key % 3)) for key in keys]
    order = guarded(lambda: ranking(chosen, contract, keys, labels))
    # The native way refits those that it offers, which the reference only names.
    return [*log[:len(log) - (len(chosen.tried))], order, chosen.last]


def test_learners_are_ranked_as_the_reference_ranks_them() -> None:
    for seed in range(1000):
        assert ranked(names_ranked, seed) == ranked(portfolio_reference.ranked, seed), seed


def test_what_learners_raise_and_answers_that_have_no_truth() -> None:
    class Refusing:
        def __bool__(self) -> bool:
            raise ValueError("no truth")

    def learner(answer: Callable[[Any], Any]) -> Callable[..., Module]:
        return lambda contract, keys, labels: Answers(answer)
    chosen = Portfolio([("odd", learner(lambda value: 0)), ("right", learner(lambda value: value))],
                       agree=lambda left, right: Refusing() if left != right else True)
    assert len(chosen.ranked(CONTRACT, range(1, 9), range(1, 9)).builders) == 1 and chosen.last == {"odd": 0, "right": 2}

    def interrupted(value: Any) -> Any:
        raise KeyboardInterrupt
    stopped = Portfolio([("right", learner(lambda value: value)), ("stops", learner(interrupted)), ("later", learner(lambda value: value))])
    with pytest.raises(KeyboardInterrupt):
        stopped.ranked(CONTRACT, range(9), range(9))
    assert stopped.last == {"right": 2}
