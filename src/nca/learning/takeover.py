"""Teach a machine by takeover (THEORY §52).

A learner acts through episodes while a teacher watches. At the first action
the teacher would not have chosen, the teacher takes over: it gives the right
action there and for the rest of the episode. Those are the demonstrated
actions, and they are the teacher's effort.

With a teacher who also answers histories the learner names, each takeover
yields a suffix separating two histories the conjecture merged
(``NCA.takeover_exposes_merged_histories``), which adds a state
(``NCA.takeover_adds_a_state``); the takeovers are then bounded by the states
of the machine taught (``NCA.separated_histories_bound``). Without such answers
the learner merges states on the episodes that were taken over, and only the
counting bound of §52.3 applies.

Given helpers, such as skills taught earlier, a state's action may be a
helper's answer on the history so far (§52.5). A demonstrated action is then
explained by every choice that produces it, and the machine taught can be as
small as the rule that chooses between the helpers.

A teacher may also take over late (§52.6). A wrong action then takes effect and
the episode leaves the teacher's path. The learner cannot tell which of its
latest actions was the wrong one, so it leaves them unjudged and learns from
what the teacher shows from the takeover on.

A teacher may choose freely among several good actions (§52.7). Its choices
then vary and its judgements do not, so the learner keeps the actions known
good and known bad after each history, and two histories may share a state
unless an action is known good at one and known bad at the other
(``NCA.conflicting_judgements_separate``).

The taught machine is a proposal. Admission needs fresh episodes of its own.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable, Iterable, Sequence
from dataclasses import dataclass
from itertools import accumulate
from typing import Any, Protocol

from nca import native
from nca.learning.state_machine import UNBOUNDED, Delegate, Helper, Machine, Word

UNLABELLED = ("unlabelled",)
"""The answer of a state for which no action was ever seen."""


class Session(Protocol):
    """One episode: observations arrive in turn and each is answered by an action."""

    def observation(self) -> Hashable | None:
        """The next observation, or ``None`` once the episode is over."""

    def act(self, action: Any) -> None:
        """Apply the action chosen for the latest observation."""


Start = Callable[[], Session]
"""Begins an episode from a fresh starting condition."""
Teacher = Callable[[Word], Any]
"""The right action after a history of observations."""
Episode = tuple[Word, tuple[Any, ...]]
"""The observations of one episode and the right action after each."""


@dataclass(frozen=True)
class Taught:
    """A taught machine and what teaching it cost."""

    machine: Machine
    passed: bool
    """Whether teaching ended on the required run of clean episodes."""
    takeovers: int
    """Episodes the teacher took over, or marked at their end as having gone wrong."""
    demonstrated: int
    """Actions the teacher supplied from each takeover to the end of its episode."""
    questions: int
    """Answers asked for on histories that had not occurred."""
    episodes: int
    mistakes: int = 0
    """Wrong actions of the learner that took effect, which only a late teacher allows."""


Choices = Iterable[Any]
"""The answers that explain one action: the action itself and a ``Delegate`` for each helper that gave it."""


class Numbers:
    """The kernel's numbers for a caller's observations and actions: equal ones have the same, ``UNLABELLED`` has 0."""

    def __init__(self, symbols: Iterable[Hashable] = (), actions: Iterable[Any] = (UNLABELLED,)) -> None:
        self.symbols = list(symbols)
        self.actions = list(actions)
        self.symbol_numbers = {symbol: number for number, symbol in enumerate(self.symbols)}
        self.action_numbers = {action: number for number, action in enumerate(self.actions)}

    def symbol(self, symbol: Hashable) -> int:
        number = self.symbol_numbers.setdefault(symbol, len(self.symbols))
        if number == len(self.symbols):
            self.symbols.append(symbol)
        return number

    def action(self, action: Any) -> int:
        number = self.action_numbers.setdefault(action, len(self.actions))
        if number == len(self.actions):
            self.actions.append(action)
        return number

    def choice(self, choice: Any) -> int:
        return -1 - choice.helper if isinstance(choice, Delegate) else self.action(choice)

    def machine(self, moves: Sequence[int], answers: Sequence[int]) -> Machine:
        """The machine that the kernel's numbers describe."""
        numbers = iter(moves)
        return Machine({(state, self.symbols[symbol]): following
                        for state, symbol, following in zip(numbers, numbers, numbers, strict=True)},
                       tuple([self.actions[answer] if answer >= 0 else Delegate(-1 - answer) for answer in answers]))


def merge_states(episodes: Iterable[Episode]) -> Machine:
    """The machine left by greedily merging the states of the histories given.

    Histories are taken shortest first, and each joins the earliest state whose
    actions never contradict its own on anything seen. A state with no action
    seen answers ``UNLABELLED``; a history leaving what was seen has no transition.
    """
    kernel = native.load("teaching")
    if kernel is None:
        return merge_choices((seen, [(action,) for action in actions]) for seen, actions in episodes)
    numbers = Numbers()
    try:
        merged = kernel.merge_episodes(episodes, numbers.symbol_numbers, numbers.action_numbers, numbers.symbol,
                                       numbers.choice)
    except kernel.TeachingError:
        raise ValueError("an episode has observations and as many actions") from None
    return numbers.machine(kernel.taught_moves(merged), kernel.taught_answers(merged))


def merge_choices(episodes: Iterable[tuple[Word, Sequence[Choices | None]]]) -> Machine:
    """As ``merge_states``, where several choices may explain an action, or ``None`` leaves it unjudged.

    Histories share a state while some choice explains all of it.
    """
    kernel = native.load("teaching")
    if kernel is None:
        from nca.learning.references import takeover as reference
        return reference.merge((seen, tuple([None if choices is None else reference.Evidence(frozenset(choices))
                                             for choices in steps])) for seen, steps in episodes)
    numbers = Numbers()
    seen_numbers, ends, rows = array("q"), array("q"), []
    for seen, steps in episodes:
        for symbol, choices in zip(seen, steps, strict=True):
            seen_numbers.append(numbers.symbol(symbol))
            rows.append([] if choices is None else [1, len(told := [numbers.choice(each) for each in choices]), 0, *told])
        ends.append(len(seen_numbers))
    merged = kernel.merge_histories(seen_numbers, ends, array("q", [word for row in rows for word in row]),
                                    array("q", accumulate(map(len, rows))))
    return numbers.machine(kernel.taught_moves(merged), kernel.taught_answers(merged))


_OVER, _REFUSED, _UNLIKE = -1, -2, -3
_NOTHING = memoryview(b"")


class _Classroom:
    """What native teaching asks of its caller: the episodes, the teacher and the helpers."""

    def __init__(self, start: Start, teacher: Teacher, ask: Teacher | None, helpers: Sequence[Helper],
                 delay: Callable[[], int] | None, accepts: Callable[[Word, Any], bool] | None) -> None:
        self.start, self.teacher, self.asked, self.helpers = start, teacher, ask, helpers
        self.delay, self.accepts = delay, accepts
        self.numbers = Numbers()
        self.session: Session | None = None
        self.seen: Word = ()
        self.helped: list[Any] = []
        self.shown: Any = None
        self.right: list[Any] = []
        self.answers = (self._begin, self._observe, self._help, self._show, self._judge, self._late, self._act,
                        self._follow, self._answer)

    def ask(self, question: int, number: int, history: memoryview = _NOTHING) -> int:
        return self.answers[question](number, history)

    def _chosen(self, choice: int) -> Any:
        return self.numbers.actions[choice] if choice >= 0 else self.helped[-1 - choice]

    def _begin(self, number: int, history: memoryview) -> int:
        self.session, self.seen, self.right = self.start(), (), []
        return 0

    def _observe(self, number: int, history: memoryview) -> int:
        assert self.session is not None
        symbol = self.session.observation()
        if symbol is None:
            return _OVER
        self.seen = (*self.seen, symbol)
        self.helped = []
        return self.numbers.symbol(symbol)

    def _help(self, number: int, history: memoryview) -> int:
        try:
            answer = self.helpers[number](self.seen)
        except ValueError:
            self.helped.append(None)
            return _REFUSED
        self.helped.append(answer)
        try:
            return self.numbers.action(answer)
        except TypeError:  # what cannot be hashed is no action
            return _UNLIKE

    def _show(self, number: int, history: memoryview) -> int:
        self.shown = self.teacher(self.seen)
        self.right.append(self.shown)
        return self.numbers.action(self.shown)

    def _judge(self, number: int, history: memoryview) -> int:
        assert self.accepts is not None
        action = self._chosen(number)
        stands = bool(self.accepts(self.seen, action))
        self.numbers.action(action)
        return stands

    def _late(self, number: int, history: memoryview) -> int:
        assert self.delay is not None
        return max(0, min(self.delay(), UNBOUNDED))

    def _act(self, number: int, history: memoryview) -> int:
        assert self.session is not None
        self.session.act(self._chosen(number))
        return 0

    def _follow(self, number: int, history: memoryview) -> int:
        assert self.session is not None
        self.session.act(self.shown)
        return 0

    def _answer(self, number: int, history: memoryview) -> int:
        assert self.asked is not None
        return self.numbers.action(self.asked(tuple([self.numbers.symbols[symbol] for symbol in history])))


def teach(start: Start, teacher: Teacher, *, clean: int, max_episodes: int, ask: Teacher | None = None,
          max_states: int = UNBOUNDED, helpers: Sequence[Helper] = (), delay: Callable[[], int] | None = None,
          unjudged: int = 0, max_takeovers: int = UNBOUNDED,
          accepts: Callable[[Word, Any], bool] | None = None) -> Taught:
    """Teach by takeover until ``clean`` episodes in a row need none, or a limit is reached.

    The teacher corrects the first wrong or refused action before it takes
    effect, so every episode follows the teacher's path. With ``ask``, a teacher
    who answers any history, the learner keeps an observation table; without it,
    the learner merges states on the episodes that were taken over. ``helpers``
    apply to merging only: an action of the taught machine may then be a
    ``Delegate`` to one of them.

    ``delay`` makes the teacher late: it gives, for each first wrong action, the
    steps that pass before the teacher takes over, during which the learner's
    actions take effect. The learner's last ``unjudged`` actions before a
    takeover, or before the end of an episode that went wrong, are then
    recorded as neither right nor wrong. ``unjudged`` must be at least the
    longest delay, or a wrong action is recorded as right
    (``NCA.judged_actions_are_right``).

    ``accepts`` says whether the teacher lets an action stand after a history,
    for a teacher who may take any of several good actions. The learner then
    merges on the actions known good and known bad. It needs an immediate
    teacher: a late takeover does not say which action was bad, and with no
    action known bad nothing keeps two histories apart.
    """
    if any(type(limit) is not int or limit < 1 for limit in (clean, max_episodes, max_states, max_takeovers)):
        raise ValueError("positive limits are required")
    if ask is not None and (helpers or delay is not None):
        raise ValueError("helpers and a late teacher apply to teaching by demonstration only")
    if type(unjudged) is not int or unjudged < 0 or (delay is None and unjudged):
        raise ValueError("unjudged actions are a count that applies to a late teacher")
    if accepts is not None and (ask is not None or delay is not None):
        raise ValueError("a judging teacher applies to immediate teaching by demonstration only")
    kernel = native.load("teaching")
    if kernel is None:
        from nca.learning.references import takeover as reference
        return reference.teach(start, teacher, clean=clean, max_episodes=max_episodes, ask=ask, max_states=max_states,
                               helpers=helpers, delay=delay, unjudged=unjudged, max_takeovers=max_takeovers,
                               accepts=accepts)
    caller, counts = _Classroom(start, teacher, ask, helpers, delay, accepts), array("q", bytes(48))
    limits = [min(limit, UNBOUNDED) for limit in (clean, max_episodes, max_takeovers, max_states)]
    taught = kernel.teach(*limits, len(helpers), min(unjudged, UNBOUNDED), ask is not None, delay is not None,
                          accepts is not None, counts, caller.ask)
    run, takeovers, demonstrated, questions, episodes, mistakes = counts
    return Taught(caller.numbers.machine(kernel.taught_moves(taught), kernel.taught_answers(taught)), run >= clean,
                  takeovers, demonstrated, questions, episodes, mistakes)


@dataclass(frozen=True)
class Practice:
    """How a machine did until the teacher took over once, or none was needed for long enough."""

    clean: int
    """The episodes that needed no takeover; one more had it if ``shown`` is there."""
    shown: Episode | None
    """The observations of the episode that the teacher took over and the right action after each."""
    demonstrated: int
    """How many of them the teacher made take effect."""


def practise(start: Start, teacher: Teacher, machine: Machine, helpers: Sequence[Helper], *, clean: int,
             max_episodes: int) -> Practice:
    """Let a machine act until the teacher corrects it once, or for ``clean`` episodes, or ``max_episodes`` if fewer."""
    kernel = native.load("teaching")
    if kernel is None:
        from nca.learning.references import takeover as reference
        return reference.practise(start, teacher, machine, helpers, clean=clean, max_episodes=max_episodes)
    caller, counts = _Classroom(start, teacher, None, helpers, None, None), array("q", bytes(48))
    moves = [number for (state, symbol), following in machine.transitions.items()
             for number in (state, caller.numbers.symbol(symbol), following)]
    kernel.practise(array("q", moves), array("q", map(caller.numbers.choice, machine.outputs)), min(clean, UNBOUNDED),
                    min(max_episodes, UNBOUNDED), len(helpers), counts, caller.ask)
    _, takeovers, demonstrated, _, episodes, _ = counts
    return Practice(episodes - takeovers, (caller.seen, tuple(caller.right)) if takeovers else None, demonstrated)
