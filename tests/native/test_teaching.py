"""Native teaching by takeover against its Python reference, with everything it asks its caller compared."""

import pickle
import random
import sys
from array import array
from collections import Counter
from collections.abc import Callable, Hashable, Sequence
from typing import Any

import pytest
from reference import amending as reference
from reference.learning import apprentice as apprentice_reference
from reference.learning import takeover as takeover_reference
from repeated import growth
from without_kernel import without_kernel

from nca import native
from nca.learning import amending
from nca.learning.apprentice import Apprentice
from nca.learning.state_machine import Delegate, Machine, Word
from nca.learning.takeover import UNLABELLED, Taught, merge_states, teach

pytestmark = pytest.mark.skipif(native.load("teaching") is None, reason="needs the native teaching kernel")
ALPHABETS: tuple[tuple[Hashable, ...], ...] = (("a", "b", "c"), (0, 1), (("x", 1), "y", 2.5, None))
ACTIONS: tuple[tuple[Any, ...], ...] = (("left", "right", "stay"), (0, 1), ("go", ("turn", 2), None))


class School:
    """A random rule with episodes, a teacher and helpers, the same for one seed."""

    def __init__(self, seed: int, mode: str) -> None:
        source = random.Random(seed)
        self.log: list[object] = []
        self.random = random.Random(seed + 1)
        self.alphabet = tuple(symbol for symbol in source.choice(ALPHABETS) if symbol is not None)
        self.actions = source.choice(ACTIONS)
        self.states = source.randint(1, 5)
        self.moves = {(state, symbol): source.randrange(self.states) for state in range(self.states)
                      for symbol in self.alphabet}
        self.right = [source.choice(self.actions) for _ in range(self.states)]
        self.good = [{right, *(action for action in self.actions if source.random() < .4)} for right in self.right]
        self.mode, self.error_rate, self.breaks_at = mode, source.choice((0, 0, .02)), source.choice((None, None, 300))
        self.limits: dict[str, Any] = {
            "clean": source.randint(1, 8), "max_episodes": source.randint(1, 50),
            "max_states": source.choice((1 << 70, source.randint(1, 8))),
            "max_takeovers": source.choice((1 << 62, source.randint(1, 20)))}
        if mode == "answering":
            self.limits["ask"] = self.ask
        else:
            self.limits["helpers"] = [self.helper(source.randrange(1 << 30)) for _ in range(source.randint(0, 3))]
        if mode == "judging":
            self.limits["accepts"] = self.accepts
        if mode == "late":
            self.limits["delay"] = self.delay
            self.limits["unjudged"] = source.randint(0, 3)

    def note(self, *what: object) -> None:
        self.log.append(what)
        if len(self.log) == self.breaks_at:
            raise LookupError("the teacher has left")

    def state(self, history: Word) -> int:
        state = 0
        for symbol in history:
            state = self.moves[state, symbol]
        return state

    def told(self, history: Word) -> Any:
        return (self.random.choice(self.actions) if self.random.random() < self.error_rate else
                self.right[self.state(history)])

    def teacher(self, history: Word) -> Any:
        self.note("teacher", history)
        return self.told(history)

    def ask(self, history: Word) -> Any:
        self.note("ask", history)
        return self.told(history)

    def accepts(self, history: Word, action: Any) -> bool:
        self.note("accepts", history, action)
        return action in self.good[self.state(history)]

    def delay(self) -> int:
        self.note("delay")
        return self.random.randrange(4)

    def helper(self, own: int) -> Any:
        def answer(history: Word) -> Any:
            self.note("helper", own, history)
            chosen = random.Random(f"{own}:{self.state(history)}")
            if chosen.random() < .2:
                raise ValueError("no answer")
            return chosen.choice((*self.actions, ["not an action"]))
        return answer

    def start(self) -> "School":
        self.note("start")
        self.left = self.random.randrange(12)
        return self

    def observation(self) -> Hashable | None:
        self.note("observation")
        self.left -= 1
        return self.random.choice(self.alphabet) if self.left >= 0 else None

    def act(self, action: Any) -> None:
        self.note("act", action)


def moves_of(machine: Machine) -> tuple[object, ...]:
    return list(machine.transitions.items()), machine.outputs


def outcome(school: School, teaching: Callable[..., Taught]) -> object:
    try:
        taught = teaching(school.start, school.teacher, **school.limits)
    except (LookupError, TypeError) as error:
        return type(error), str(error)
    return moves_of(taught.machine), taught


@pytest.mark.parametrize("mode", ["showing", "answering", "judging", "late"])
def test_teaching_asks_and_learns_what_the_reference_does(mode: str) -> None:
    found: Counter[str] = Counter()
    for seed in range(250):
        ours, theirs = School(seed, mode), School(seed, mode)
        assert outcome(ours, teach) == outcome(theirs, takeover_reference.teach), seed
        assert ours.log == theirs.log, seed
        found["broken" if len(ours.log) == ours.breaks_at else "whole"] += 1
    assert found["broken"] and found["whole"]


def amended(module: Any, school: School) -> object:
    """Teaches a machine whose first helper may be a part that is shown more, and goes on with it after a refusal."""
    limits = {name: school.limits[name] for name in ("clean", "max_episodes", "max_takeovers")}
    helpers = school.limits["helpers"]
    if school.states % 2:
        shown = [(tuple(school.alphabet[:length]), tuple(school.right[:length])) for length in range(1, min(len(school.right), len(school.alphabet)) + 1)]
        helpers = [module.Amendable(tuple(shown)), *helpers]
    try:
        first, once = module.teach_amendable(school.start, school.teacher, helpers=helpers, **limits)
        learner, again = module.teach_amendable(school.start, school.teacher, learner=first, **limits)
    except LookupError as error:
        return type(error), str(error)
    return moves_of(learner.machine), learner.shown, learner.states, [(moves_of(taught.machine), taught) for taught in (once, again)]


def test_a_machine_with_parts_that_are_amended_is_taught_as_the_reference_does() -> None:
    for seed in range(400):
        ours, theirs = School(seed, "showing"), School(seed, "showing")
        ours.breaks_at = theirs.breaks_at = None
        assert amended(amending, ours) == amended(reference, theirs), seed
        asked, wanted = ([entry for entry in school.log if entry[0] != "helper"] for school in (ours, theirs))  # type: ignore[index]
        assert asked == wanted, seed
        assert set(ours.log) == set(theirs.log) and len(ours.log) <= len(theirs.log), seed


def test_what_a_caller_raises_ends_the_teaching_with_parts() -> None:
    for seed in range(300):
        school = School(seed, "showing")
        school.breaks_at = 1 + seed % 150
        found = amended(amending, school)
        assert (found == (LookupError, "the teacher has left")) == (len(school.log) == school.breaks_at), seed


def described(machine: Any, histories: Sequence[Word], kind: type) -> list[object]:
    """A machine with everything beneath it and what it answers."""
    told: list[object] = [moves_of(machine.machine), machine.shown, machine.states]
    for history in histories:
        told.append(repr(machine.choice(history)))
        try:
            told.append(repr(machine(history)))
        except ValueError:
            told.append("refused")
    return [told, *[described(helper, histories, kind) if isinstance(helper, kind) else helper for helper in machine.helpers]]


def answering(own: int) -> Any:
    def answer(history: Word) -> Any:
        chosen = random.Random(f"{own}{history[-2:]}")
        if chosen.random() < .1:
            raise ValueError("no answer")
        return chosen.choice(("left", "right", ["no action"]))
    return answer


def weighed(module: Any, seed: int) -> list[object]:
    """Machines with parts of parts, shown random episodes one after another. None changes one that was there before."""
    source = random.Random(seed)
    helpers = [answering(own) for own in range(source.randrange(3))]
    symbols, actions = (0, 1, "b")[:source.randint(1, 3)], ("left", "right", ("turn", 2))

    def episode() -> tuple[Word, tuple[Any, ...]]:
        seen = tuple(source.choices(symbols, k=source.randint(0, 9)))
        return seen, tuple([actions[sum(map(symbols.index, seen[:step + 1])) % 3] if source.random() < .97
                            else source.choice((*actions, amending.UNJUDGED)) for step in range(len(seen))])

    def made(depth: int) -> Any:
        below = [made(depth - 1) for _ in range(source.randint(1, 2))] if depth else []
        plain = [one for one in helpers if source.random() < .5]
        return module.Amendable(tuple([episode() for _ in range(source.randrange(3) if depth else source.randint(2, 6))]), (*below, *plain))
    first = current = made(2)
    histories = [tuple(source.choices((*symbols, "never"), k=source.randrange(5))) for _ in range(6)]
    before = described(first, histories, module.Amendable)
    for _ in range(source.randint(1, 9)):
        current = current.amended(episode())
    assert described(first, histories, module.Amendable) == before
    return [nameless(before), nameless(described(current, histories, module.Amendable))]


def nameless(told: Any) -> Any:
    return [nameless(one) for one in told] if isinstance(told, list) else "a function" if callable(told) else told


def test_parts_of_parts_are_weighed_as_the_reference_weighs_them() -> None:
    changed = 0
    for seed in range(800):
        mine = weighed(amending, seed)
        assert mine == weighed(reference, seed), seed
        changed += mine[0][1:] != mine[1][1:]
    assert changed > 20


def test_amending_again_and_again_takes_no_more_memory() -> None:
    amended_often = """
from nca.learning.amending import Amendable
shown = [((1, 0, 2, 1)[:length], ("left", "right", "left", "stay")[:length]) for length in range(5)]
def lesson():
    learner = Amendable(helpers=(Amendable(shown[:2]),))
    for episode in shown:
        learner = learner.amended(episode)
"""
    assert growth(amended_often, "lesson()", 50, 1500) < .1


def test_numbers_that_describe_no_machine_are_refused() -> None:
    kernel, counts = native.load("teaching"), array("q", bytes(48))
    for moves, answers in (([], []), ([0, 0], [0]), ([0, 0, 1], [0]), ([1, 0, 0], [0]), ([0, -1, 0], [0]), ([0, 1 << 31, 0], [0])):
        with pytest.raises(kernel.TeachingError):
            kernel.practise(array("q", moves), array("q", answers), 1, 1, 0, counts, lambda question, number, history: -1)


def episodes(source: random.Random) -> list[tuple[Word, tuple[Any, ...]]]:
    actions = ("left", "right", Delegate(0), Delegate(1))[:source.randint(1, 4)]
    lengths = [source.randrange(9) for _ in range(source.randrange(9))]
    return [(tuple(source.choices((0, 1, "b"), k=length)), tuple(source.choices(actions, k=length))) for length in lengths]


def test_merged_machines_match() -> None:
    for seed in range(1500):
        shown = episodes(random.Random(seed))
        assert moves_of(merge_states(shown)) == moves_of(takeover_reference.merge_states(shown)), seed
    with pytest.raises(ValueError, match="as many actions"):
        merge_states([((0, 1), ("left",))])


def trained(seed: int, times: int, learner: Apprentice | None = None) -> tuple[Apprentice, list[object]]:
    source = random.Random(seed)
    if learner is None:
        learner = Apprentice(unjudged=source.randint(1, 3), needed=source.randint(1, 3),
                             share=source.choice((0, .25, .9)), rounds=source.randint(1, 5))
    told: list[object] = []
    for _ in range(times):
        seen = tuple(source.choices(("u", 0, (1, 2)), k=source.randrange(10)))
        played = source.choices(("left", "right", None, UNLABELLED), k=source.randint(0, len(seen)))
        shown = source.choices(("left", "right", None), k=len(seen) - len(played))
        learner.taken_over(seen, played, shown, asked=source.random() < .3, late=source.choice((0, 0, 1, 2)))
        told += (moves_of(learner.machine), learner.takeovers, learner.action((*seen[:3], "u")), learner.action(("new",)))
    return learner, told


def test_an_apprentice_judges_marks_as_the_reference_does() -> None:
    for seed in range(300):
        _, mine = trained(seed, 8)
        with without_kernel("teaching", apprentice_reference):
            assert trained(seed, 8)[1] == mine, seed


def test_a_saved_apprentice_goes_on_as_it_was() -> None:
    for seed in range(100):
        learner, _ = trained(seed, 5)
        restored = pickle.loads(pickle.dumps(learner))
        assert moves_of(restored.machine) == moves_of(learner.machine)
        with without_kernel("teaching", apprentice_reference):
            other = pickle.loads(pickle.dumps(learner))
        assert trained(seed + 1, 4, learner)[1] == trained(seed + 1, 4, restored)[1] == trained(seed + 1, 4, other)[1]


def test_an_apprentice_saved_with_its_histories_is_read() -> None:
    state = {"unjudged": 2, "needed": 2, "share": .25, "rounds": 4, "takeovers": 2, "machine": None,
             "_episodes": [("a", "b"), ("a",)], "_good": {("a", "b"): Counter({"left": 1})},
             "_marks": {("a",): Counter({"right": 2}), ("a", "b"): Counter()}, "_believed": {("a",): frozenset({"right"})}}
    learner = object.__new__(Apprentice)
    learner.__setstate__(state)
    assert learner.takeovers == 2 and learner.action(("a", "b")) == "left" and learner.action(("a",)) != "right"
    learner.taken_over(("a",), [], ["left"], asked=True)
    assert learner.action(("a",)) == "left"


def test_numbers_that_describe_no_apprentice_are_refused() -> None:
    kernel = native.load("teaching")
    words = trained(3, 5)[0].__getstate__()["learned"]
    broken: Sequence[Any] = [words[:size] for size in range(len(words))]
    for numbers in (*broken, words[:1] + words, words[:0]):
        with pytest.raises(kernel.ApprenticeError):
            kernel.read_apprenticeship(kernel.apprenticeship(1, 1, .5, 1), numbers)


def test_none_is_bad_where_a_judging_teacher_refuses_it() -> None:
    """``None`` is an action like any other, also when it is refused."""
    def good(history: Word) -> Any:
        return None if len(history) % 2 else "go"

    def taught(teaching: Callable[..., Taught]) -> Taught:
        school = School(0, "judging")
        school.breaks_at = None
        return teaching(school.start, good, clean=20, max_episodes=200, accepts=lambda history, action: action == good(history))
    result = taught(teach)
    assert result.passed and set(result.machine.outputs) >= {None, "go"}
    assert moves_of(taught(takeover_reference.teach).machine) == moves_of(result.machine)


@pytest.mark.skipif(sys.platform == "win32", reason="reads the process's memory")
def test_teaching_again_and_again_keeps_no_memory() -> None:
    merging = """
from nca.learning.takeover import merge_states
shown = [(tuple([(seed + step) % 3 for step in range(200)]), ("left", "right") * 100) for seed in range(3)]
"""
    assert growth(merging, "merge_states(shown)", 100, 1000) < .1
    teaching = """
from nca.learning.takeover import teach
class Steps:
    left = 12
    def observation(self):
        self.left -= 1
        return self.left % 3 if self.left else None
    def act(self, action):
        pass
def lesson():
    teach(Steps, lambda seen: "go" if len(seen) % 3 else "stay", clean=20, max_episodes=40)
"""
    assert growth(teaching, "lesson()", 50, 500) < .1
