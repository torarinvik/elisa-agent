"""Which experts are asked, in what order, and how installing one bears on it (§83)."""
import itertools
import math
from random import Random
from types import SimpleNamespace

import numpy as np
import pytest

from nca.abi import Contract, Manifest, Message, Request
from nca.choosing import Chain, Chooser, Keys, Plain, Records, Routed, fitting
from nca.exploring import Counts, Exploring, Weighing
from nca.kernel import Kernel
from nca.memory import WorkingMemory
from nca.thinking import Opinion, Thought, Thresholds, think, through
from nca.workspace import Workspace


class Knows:
    """A concept that answers the situations it knows and has nothing to say of any other."""

    def __init__(self, *known: int, answer: object = None) -> None:
        self.known, self.answer, self.cost = known, answer, 1.0

    def think(self, memory: WorkingMemory) -> Opinion:
        if memory.back("seen", 0) not in self.known:
            return Opinion()
        return Opinion([1.0], [self.known if self.answer is None else self.answer])


def memory(seen: object) -> WorkingMemory:
    held = WorkingMemory({"seen": 1})
    held.write("seen", seen)
    return held


def keyed(keys: dict[str, np.ndarray], description: np.ndarray) -> Keys:
    made = Keys(lambda held: description)
    for name, key in keys.items():
        made.add(name, key)
    return made


@pytest.mark.parametrize("magnitude", [1e308, 1e-300, 5e-324])
def test_keys_preserve_direction_before_single_precision_storage(magnitude: float) -> None:
    with np.errstate(all="raise"):
        keys = Keys(lambda held: np.array([0.0, magnitude]))
        keys.add("first", np.array([magnitude, 0.0]))
        keys.add("second", np.array([0.0, magnitude]))
        assert keys.chances(memory(0), ["first", "second"])[1] > 0.99


def test_sharp_keys_normalize_multiple_keys_and_unkeyed_experts() -> None:
    keys = Keys(lambda held: np.array([1.0, 0.0]), sharpness=1.7e308)
    keys.add("excluded", np.array([1.0, 0.0]))
    keys.add("opposite", np.array([-1.0, 0.0]))
    keys.add("pair", np.array([0.0, 1.0]))
    keys.add("pair", np.array([0.0, -1.0]))
    keys.add("single", np.array([0.0, 1.0]))
    with np.errstate(all="raise"):
        assert keys.chances(memory(0), ["opposite", "pair", "single", "none"]) == [0.0, 2 / 3, 1 / 3, 0.0]
        assert keys.chances(memory(0), ["opposite", "none"]) == [0.5, 0.5]
        assert keys.chances(memory(0), ["a", "b"]) == [0.5, 0.5]


def offered(experts: dict[str, Knows], ordering: Keys) -> list[str]:
    return [name for name, _ in Chooser(experts, ordering).offers(memory(0))]


def random_keys(count: int, seed: int) -> tuple[dict[str, np.ndarray], np.ndarray]:
    """Keys of small whole numbers, so that many score the same."""
    draw = np.random.default_rng(seed)
    return ({f"expert-{place}": draw.integers(-1, 2, 2).astype(np.float32) for place in range(count)},
            draw.integers(-1, 2, 2).astype(np.float32))


@pytest.mark.parametrize("seed", range(30))
def test_installing_an_expert_moves_the_others_one_place_at_most(seed: int) -> None:
    """installing_keeps_order and shortlist_gains_only_newest (83.1), shortlisted_if_few_score_more (83.2)."""
    keys, description = random_keys(12, seed)
    *older, newest = keys
    ordering = keyed(keys, description)
    experts: dict[str, Knows] = {name: Knows() for name in older}
    before = offered(experts, ordering)
    experts[newest] = Knows()
    after = offered(experts, ordering)
    assert [name for name in after if name != newest] == before
    for count in range(1, 13):
        assert set(after[:count]) <= {newest, *before[:count]}

    def score(name: str) -> float:
        return float(keys[name] @ description) / max(1e-9, float(np.linalg.norm(keys[name])))

    as_much = sum(score(name) >= score(newest) - 1e-6 for name in older)
    assert after.index(newest) <= as_much


@pytest.mark.parametrize("seed", range(30))
def test_every_order_finds_the_only_expert_that_confirms(seed: int) -> None:
    """some_confirms_iff and only_confirmer_found (83.3), and the order alone sets what asking costs."""
    keys, description = random_keys(9, seed)
    wanted = Random(seed).choice([*keys, None])
    experts = {name: Knows(*([7] if name == wanted else [])) for name in keys}
    held = memory(7)
    for ordering in (Plain(), keyed(keys, description)):
        chooser = Chooser(experts, ordering)
        choice, names = chooser.at(held), [(name,) for name, _ in chooser.offers(held)]
        thought = think(choice, held, Thresholds(prob=0.5))
        if wanted is None:
            assert thought.out is None and thought.asked == len(experts)
        else:
            assert choice.held == (wanted,) and thought.asked == 1 + names.index((wanted,))
        assert choice.asked == names[:thought.asked]


def test_a_good_key_reaches_an_expert_that_came_last() -> None:
    experts = {f"old-{place}": Knows(place) for place in range(50)}
    keys = Keys(lambda held: np.eye(51, dtype=np.float32)[held.back("seen", 0)])
    for place, name in enumerate(experts):
        keys.add(name, np.eye(51, dtype=np.float32)[place])
    chooser = Chooser(experts, keys, count=1)
    assert think(chooser.at(memory(50)), memory(50), Thresholds(prob=0.5)).out is None
    experts["new"] = Knows(50)
    keys.add("new", np.eye(51, dtype=np.float32)[50])
    assert think(chooser.at(memory(50)), memory(50), Thresholds(prob=0.5)).asked == 1
    assert think(Chooser(experts).at(memory(50)), memory(50), Thresholds(prob=0.5)).asked == 51


def test_an_expert_installed_is_given_its_place() -> None:
    """86.4: asked first where situations are like its key, and the others as before elsewhere."""
    experts = {f"old-{place}": Knows(place) for place in range(50)}
    keys = Keys(lambda held: np.eye(51, dtype=np.float32)[held.back("seen", 0)])
    for place, name in enumerate(experts):
        keys.add(name, np.eye(51, dtype=np.float32)[place])
    chooser = Chooser(experts, keys, count=1)
    before = chooser.offers(memory(7))
    chooser.install("new", Knows(50), np.eye(51, dtype=np.float32)[50])
    assert chooser.offers(memory(50))[0][0] == "new" and chooser.offers(memory(7))[0][0] == before[0][0]
    with pytest.raises(ValueError):
        chooser.install("new", Knows(50))
    with pytest.raises(TypeError):
        Chooser(SimpleNamespace(**experts).__dict__.items().mapping).install("other", Knows(1))


def test_only_so_many_are_offered_and_only_those_that_fit() -> None:
    experts = {name: Knows() for name in "abcd"}
    chooser = Chooser(experts, fits=lambda held: ("d", "missing", "b", "a"), count=2)
    choice = chooser.at(memory(0))
    assert think(choice, memory(0), Thresholds(prob=0.5), passes=2).asked == 4
    assert choice.asked == [("d",), ("b",), ("d",), ("b",)]
    assert think(Chooser(experts, fits=lambda held: ()).at(memory(0)), memory(0), passes=2).asked == 0
    with pytest.raises(ValueError):
        Chooser(experts, count=0)


def test_an_expert_without_a_key_is_asked_last() -> None:
    keys = keyed({"b": np.array([1.0, 0.0]), "c": np.array([0.0, 1.0])}, np.array([0.0, 2.0]))
    assert offered({name: Knows() for name in "abc"}, keys) == ["c", "b", "a"]
    assert offered({"a": Knows()}, keys) == ["a"]
    assert "a" not in keys and "b" in keys and len(keys) == 2


def test_chances_come_to_one_and_an_expert_has_those_of_all_its_keys() -> None:
    keys = keyed({"a": np.array([1.0, 0.0]), "b": np.array([1.0, 0.0]), "c": np.array([0.0, 1.0])},
                 np.array([1.0, 0.0]))
    even = list(keys.chances(memory(0), ["a", "b", "c"]))
    assert even[0] == even[1] > even[2] > 0 and sum(even) == pytest.approx(1.0)
    keys.add("b", np.array([5.0, 0.0]))
    uneven = list(keys.chances(memory(0), ["b", "a", "unkeyed"]))
    assert uneven[0] == pytest.approx(2 * uneven[1]) and 0 < uneven[2] < uneven[1]
    assert list(keys.chances(memory(0), [])) == []
    assert 0 < sum(Plain().chances(memory(0), list("abcdef"))) < 1


def test_every_key_is_a_vector_of_the_same_width() -> None:
    keys = keyed({"a": np.array([3.0, 4.0])}, np.zeros(2))
    for key in (np.ones(3), np.ones((1, 2)), np.array([np.nan, 1.0])):
        with pytest.raises(ValueError):
            keys.add("b", key)
    assert offered({"a": Knows()}, keys) == ["a"]
    with pytest.raises(ValueError):
        Keys(lambda held: np.ones(2), sharpness=0.0)


def test_an_expert_that_always_confirms_is_passed_over_once_it_has_failed() -> None:
    experts = {"boaster": Knows(1, 2, 3, answer="wrong"), "right": Knows(1, 2, 3, answer="right")}
    chooser = Chooser(experts, records=Records())
    outs = []
    for seen in itertools.islice(itertools.cycle((1, 2, 3)), 6):
        held = memory(seen)
        choice = chooser.at(held)
        thought = think(choice, held, Thresholds(prob=0.5))
        outs.append(thought.out)
        chooser.judge(choice, thought, float(thought.out == "right"))
    assert outs == ["wrong", "wrong", "right", "right", "right", "right"]


def test_what_is_said_of_nothing_is_not_judged() -> None:
    records = Records()
    chooser = Chooser({"a": Knows()}, records=records)
    choice = chooser.at(memory(0))
    thought = think(choice, memory(0), Thresholds(prob=0.5))
    assert thought.out is None and chooser.judge(choice, thought, 0.0) is None and records.belief("a") == 1.0
    assert chooser.judge(choice, Thought("from elsewhere", 0, 1.0, 1.0, 0.0, 0, 0.0, 0), 0.0) is None
    with pytest.raises(ValueError):
        records.note("a", 1.5)


def test_the_experts_whose_contracts_fit_are_found_with_a_request_for_each() -> None:
    kernel = Kernel([])
    kernel.install([SimpleNamespace(manifest=Manifest(name, "1", Contract((given,), "made.hypothetical")),
                                    invoke=lambda value, by=by: value * by)
                    for name, given, by in (("double", "number.hypothetical", 2),
                                            ("triple", "number.hypothetical", 3),
                                            ("spell", "word.hypothetical", 1))])
    found = fitting(kernel.templates, [Message("number.hypothetical", 5, "observed")])
    assert list(found) == ["double@1", "triple@1"]
    ask = through(kernel, Workspace(), budget=4)
    assert [ask(request).value for request in found.values()] == [10, 15]
    assert all(isinstance(request, Request) for request in found.values())


class Asks:
    """A concept that wants something fetched before it answers."""

    cost = 1.0

    def think(self, memory: WorkingMemory) -> Opinion:
        if "fetched.hypothetical" in memory.scratch:
            return Opinion([1.0], [memory.scratch.read("fetched.hypothetical")])
        return Opinion([1.0], [Request("fetched.hypothetical", ())])


def test_experts_may_ask_the_kernel_and_are_then_asked_again() -> None:
    kernel = Kernel([SimpleNamespace(manifest=Manifest("fetch", "1", Contract((), "fetched.hypothetical")),
                                     invoke=lambda: "fetched")])
    held, chooser = memory(0), Chooser({"silent": Knows(), "asks": Asks()})
    choice = chooser.at(held)
    thought = think(choice, held, Thresholds(prob=0.5), ask=through(kernel, Workspace(), budget=2))
    assert thought.out == "fetched" and choice.asked == [("silent",), ("asks",)] * 2
    assert choice.held == ("asks",)


class Adds:
    """A router that does a part of the work, adding to what is seen, and leads on."""

    def __init__(self, by: int, chooser: Chooser | None, cost: float = 1.0) -> None:
        self.by, self.chooser, self.cost = by, chooser, cost

    def route(self, held: WorkingMemory) -> Routed | None:
        if self.chooser is None:
            return None
        after = memory(held.back("seen", 0) + self.by)
        after.scratch = held.scratch
        return Routed(self.chooser, after)


class Given:
    """Stated chances."""

    def __init__(self, **chances: float) -> None:
        self.given = chances

    def chances(self, held: WorkingMemory, names: list[str]) -> list[float]:
        return [self.given[name] for name in names]


def test_a_router_leads_to_experts_that_see_what_it_made_of_the_situation() -> None:
    deep = Chooser({"knows-ten": Knows(10), "knows-five": Knows(5)})
    chooser = Chooser({"add-one": Adds(1, deep), "add-four": Adds(4, Chooser({"add-five": Adds(5, deep)}))})
    held = memory(1)
    choice = chooser.at(held)
    thought = think(choice, held, Thresholds(prob=0.5))
    assert thought.out == (10,) and thought.cost == thought.asked == len(choice.asked)
    assert chooser.judge(choice, thought, 1.0) == ("add-four", "add-five", "knows-ten")


def test_a_wrong_branch_is_left_as_soon_as_something_else_is_likelier() -> None:
    """asked_before_is_likelier (84.1)."""
    wrong = Chooser({"w1": Knows(), "w2": Knows(), "w3": Knows()}, Given(w1=0.5, w2=0.3, w3=0.2))
    right = Chooser({"r1": Knows(), "r2": Knows(7)}, Given(r1=0.1, r2=0.9))
    chooser = Chooser({"left": Adds(0, wrong), "right": Adds(0, right)}, Given(left=0.6, right=0.4))
    choice = chooser.at(memory(7))
    assert think(choice, memory(7), Thresholds(prob=0.5)).out == (7,)
    assert choice.asked == [("left",), ("right",), ("right", "r2")]


@pytest.mark.parametrize("seed", range(40))
def test_few_are_asked_before_one_that_is_likely(seed: int) -> None:
    """asked_over_levels (84.2): at most the levels over the chance of the one wanted, however many there are."""
    random = Random(seed)

    def drawn(names: list[str]) -> Given:
        weights = [random.random() ** 4 for _ in names]
        return Given(**{name: weight / sum(weights) for name, weight in zip(names, weights)})

    names = [f"e{place}" for place in range(12)]
    wanted = (random.choice(names), random.choice(names), random.choice(names))
    orders: dict[tuple[str, ...], Given] = {}

    def level(path: tuple[str, ...]) -> Chooser:
        orders[path] = drawn(names)
        experts = ({name: Adds(0, level((*path, name))) for name in names} if len(path) < 2 else
                   {name: Knows(*([7] if (*path, name) == wanted else [])) for name in names})
        return Chooser(experts, orders[path])

    choice = level(()).at(memory(7))
    thought = think(choice, memory(7), Thresholds(prob=0.5))
    chance = np.prod([orders[wanted[:depth]].given[name] for depth, name in enumerate(wanted)])
    assert choice.held == wanted and thought.asked <= 3 / chance + 1e-9


def test_the_likelier_for_its_cost_is_asked_first() -> None:
    """likelier_for_its_cost_first (84.5)."""
    dear, cheap = Knows(), Knows()
    dear.cost, cheap.cost = 8.0, 1.0
    chooser = Chooser({"dear": dear, "cheap": cheap}, Given(dear=0.8, cheap=0.2))
    for budget, asked in ((math.inf, ["cheap", "dear"]), (8.0, ["cheap"]), (0.5, [])):
        choice = chooser.at(memory(0))
        think(choice, memory(0), Thresholds(prob=0.5), budget=budget)
        assert choice.asked == [(name,) for name in asked]


def test_routers_that_lead_to_one_another_ask_nothing_twice() -> None:
    class Looks:
        """A router that leads on with the situation as it found it."""

        cost = 1.0

        def route(self, held: WorkingMemory) -> Routed | None:
            return Routed(chooser, held)

    chooser = Chooser({"one": Looks(), "other": Looks(), "silent": Knows(), "dead end": Adds(1, None)})
    choice = chooser.at(memory(0))
    assert think(choice, memory(0), Thresholds(prob=0.5)).asked == 4
    assert {path[-1] for path in choice.asked} == {"one", "other", "silent", "dead end"}


def test_a_router_s_expert_sees_what_the_kernel_answered() -> None:
    kernel = Kernel([SimpleNamespace(manifest=Manifest("fetch", "1", Contract((), "fetched.hypothetical")),
                                     invoke=lambda: "fetched")])
    held, chooser = memory(0), Chooser({"adds": Adds(1, Chooser({"asks": Asks()}))})
    thought = think(chooser.at(held), held, Thresholds(prob=0.5), ask=through(kernel, Workspace(), budget=2))
    assert thought.out == "fetched" and thought.asked == 4


def test_a_chain_that_was_found_is_asked_at_once() -> None:
    experts: dict[str, object] = {"add-one": Adds(1, Chooser({"silent": Knows(), "knows": Knows(10)}))}
    chooser, held = Chooser(experts), memory(9)
    choice = chooser.at(held)
    thought = think(choice, held, Thresholds(prob=0.5))
    path = chooser.judge(choice, thought, 1.0)
    assert path == ("add-one", "knows") and thought.asked == 3
    chain = Chain(experts, path, 2.0)
    assert think([chain], held, Thresholds(prob=0.5)).out == thought.out
    assert think([chain], memory(8), Thresholds(prob=0.5)).out is None
    for broken in (("knows", "add-one"), ("add-one",)):
        inside = {"add-one": Adds(1, None), "knows": Knows(9)}
        assert think([Chain(inside, broken, 1.0)], held, Thresholds(prob=0.5)).out is None
    with pytest.raises(ValueError):
        Chain(experts, (), 1.0)


def test_an_expert_passed_over_is_found_by_asking_out_of_turn() -> None:
    """§87.5: the first to confirm ends the step, so a better expert behind it is found only out of its turn."""
    experts = {"usual": Knows(1, answer="poor"), **{f"idle-{place}": Knows() for place in range(6)},
               "better": Knows(1, answer="good")}
    counts = Counts(lasting=5.0)

    def outcome(chooser: Chooser, steps: int) -> list[object]:
        outs = []
        for _ in range(steps):
            held = memory(1)
            choice = chooser.at(held)
            thought = think(choice, held, Thresholds(prob=0.5))
            for path in choice.asked:
                counts.note(path[-1])
            chooser.judge(choice, thought, float(thought.out == "good"))
            outs.append(thought.out)
        return outs

    assert set(outcome(Chooser(experts), 60)) == {"poor"}
    exploring = Exploring(Weighing(), {"stale": counts.stale}, rate=0.25, cap=1.0, trust=2.0)
    outs = outcome(Chooser(experts, exploring=exploring), 60)
    assert "good" in outs and outs.count("poor") > 30
    assert exploring.given_up <= 0.25 * 60


def test_asking_out_of_turn_loses_no_expert_that_would_confirm() -> None:
    experts = {f"idle-{place}": Knows() for place in range(5)} | {"knows": Knows(1)}
    exploring = Exploring(Weighing(), {"all": lambda name: 1.0}, rate=1.0, cap=1.0, trust=5.0)
    chooser = Chooser(experts, exploring=exploring)
    for _ in range(10):
        held = memory(1)
        choice = chooser.at(held)
        thought = think(choice, held, Thresholds(prob=0.5))
        assert thought.out == (1,) and len(choice.asked) == len(set(choice.asked))
        assert chooser.judge(choice, thought, 1.0) == ("knows",)


def exploratory(start: float = 1.0, rate: float = 0.0) -> Exploring:
    return Exploring(Weighing(), {"prefer": lambda name: float(name == "b")}, rate=rate, cap=1.0, start=start)


def test_only_an_executed_choice_changes_the_allowance() -> None:
    exploring = exploratory(0.5, 0.1)
    chooser = Chooser({"a": Knows(), "b": Knows()}, Given(a=0.6, b=0.4), exploring=exploring)
    held = memory(1)
    choice = chooser.at(held)
    thought = think(choice, held, budget=0.0)
    chooser.judge(choice, thought, 0.0)
    assert thought.asked == 0 and choice.explored == []
    assert exploring.allowance == 0.5 and exploring.given_up == 0.0 and exploring.trust["prefer"] == 1.0
    choice = chooser.at(held)
    thought = think(choice, held, passes=2)
    assert thought.asked == 4 and len(choice.explored) == 2
    assert exploring.allowance == pytest.approx(0.3) and exploring.given_up == pytest.approx(0.4)


def test_unvisited_branch_does_not_spend() -> None:
    exploring = exploratory()
    nested = Chooser({"a": Knows(), "b": Knows()}, Given(a=0.6, b=0.4), exploring=exploring)
    chooser = Chooser({"r": Adds(0, nested), "done": Knows(1)}, Given(r=0.55, done=0.45))
    held = memory(1)
    choice = chooser.at(held)
    thought = think(choice, held)
    assert choice.asked == [("r",), ("done",)]
    chooser.judge(choice, thought, 1.0)
    assert exploring.given_up == 0.0 and exploring.trust["prefer"] == 1.0


def test_explored_router_gets_credit_for_its_answer() -> None:
    exploring = exploratory()
    records = Records()
    nested = Chooser({"leaf": Knows(1)}, records=records)
    chooser = Chooser({"a": Knows(), "b": Adds(0, nested)}, Given(a=0.6, b=0.4), exploring=exploring)
    held = memory(1)
    choice = chooser.at(held)
    assert chooser.judge(choice, think(choice, held), 1.0) == ("b", "leaf")
    assert exploring.trust["prefer"] > 1.0
    choice = chooser.at(held)
    chooser.judge(choice, think(choice, held), 0.0)
    assert records.belief("leaf") < 1.0


def test_equal_worth_can_be_explored_without_cost() -> None:
    exploring = exploratory(0.0)
    chooser = Chooser({"a": Knows(1), "b": Knows(1)}, Given(a=0.5, b=0.5), exploring=exploring)
    held = memory(1)
    choice = chooser.at(held)
    think(choice, held)
    assert choice.held == ("b",) and exploring.given_up == 0.0


def test_invalid_key_does_not_install_a_partial_expert() -> None:
    keys = keyed({"a": np.ones(2)}, np.ones(2))
    chooser = Chooser({"a": Knows()}, keys)
    with pytest.raises(ValueError):
        chooser.install("b", Knows(), np.ones(3))
    assert "b" not in chooser.experts and "b" not in keys


def test_levels_searched_can_exceed_target_depth() -> None:
    other = Chooser({"silent": Knows()}, Given(silent=1.0))
    for _ in range(6):
        other = Chooser({"next": Adds(0, other)}, Given(next=1.0))
    chooser = Chooser({"other": Adds(0, other), "target": Knows(1)}, Given(other=0.6, target=0.4))
    held = memory(1)
    choice = chooser.at(held)
    thought = think(choice, held)
    assert choice.held == ("target",) and thought.asked == 9
    assert len(choice.held) / 0.4 < thought.asked <= max(map(len, choice.asked)) / 0.4


def test_waiting_branches_recheck_a_shared_allowance() -> None:
    exploring = exploratory(0.25)
    nested = Chooser({"a": Knows(), "b": Knows()}, Given(a=0.6, b=0.4), exploring=exploring)
    chooser = Chooser({"x": Adds(0, nested), "y": Adds(1, nested)}, Given(x=0.51, y=0.49))
    held = memory(1)
    choice = chooser.at(held)
    think(choice, held)
    assert choice.asked[:2] == [("x",), ("y",)]
    assert choice.asked.index(("x", "b")) < choice.asked.index(("x", "a"))
    assert choice.asked.index(("y", "a")) < choice.asked.index(("y", "b"))
    assert exploring.given_up == pytest.approx(0.2)
