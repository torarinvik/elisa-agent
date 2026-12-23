"""Teach by takeover a machine whose parts are shown more where they are used (THEORY §52.13).

A part taught and admitted on its own episodes may err on the episodes of
the machine that uses it: its certificate is for the histories it was drawn
on (``NCA.certificate_does_not_travel``). Where the machine delegated to a
part and the teacher took over, either the choice of the part was wrong or
the part was. The demonstrated action cannot say which.

An ``Amendable`` keeps the episodes it was shown beside the machine merged
from them, so that it can be shown one more. At a takeover the learner
weighs both readings: the episode shown to the machine alone, and the
action also shown to the part the machine delegated to, as the part's own
right action after that history. It keeps the reading that leaves the
fewest states in the machine and all its parts together, and the first on
a tie. A part amended this way is the user's copy; the part as installed
is untouched, and the whole still needs admission on fresh episodes.

Where the parts err only where the teacher's rule delegates to them, the
second reading is consistent with a machine no larger than the rule
(``NCA.amended_parts_keep_the_rule``); the first forces the machine to tell
apart the histories at which a part errs (``NCA.erring_part_is_not_the_choice``).
"""

from __future__ import annotations

from array import array
from collections.abc import Sequence
from functools import cached_property
from typing import Any
from weakref import WeakValueDictionary

from nca import native
from nca.learning.state_machine import UNBOUNDED, Delegate, Helper, Machine, Word
from nca.learning.takeover import UNLABELLED, Numbers, Start, Taught, Teacher, _Classroom

UNJUDGED = ("unjudged",)
"""Stands for the right action at a step about which nothing was shown."""
Shown = tuple[Word, tuple[Any, ...]]
"""The observations of one episode and the right action after each, or ``UNJUDGED``."""


class _Family:
    """Machines that share episodes and parts, which the kernel keeps, and the caller's helpers that they delegate to."""

    def __init__(self) -> None:
        self.kernel: Any = native.required("teaching")
        self.machines = self.kernel.amended_machines()
        self.numbers = Numbers(actions=(UNLABELLED, UNJUDGED))
        self.functions: list[Helper] = []
        # The parts that the caller made, and the caller's objects for machines of the family, which hold it.
        self.given: dict[int, Amendable] = {}
        self.made: WeakValueDictionary[int, Amendable] = WeakValueDictionary()
        # In the order in which the kernel reads it (`AmendingHeld`).
        self.caller = (self.functions, ValueError, self.numbers.symbols, self.numbers.symbol_numbers,
                       self.numbers.actions, self.numbers.action_numbers, TypeError)

    def shown(self, episode: Shown) -> int:
        """The number of an episode, which is kept."""
        seen, right = episode
        if len(seen) != len(right):
            raise ValueError("an episode has observations and as many actions")
        return int(self.kernel.show_episode(self.machines, tuple(seen), tuple(right), self.caller))

    def helper(self, helper: Helper) -> int:
        """The number of a function, or -1 - m for a part, which joins the family as machine m."""
        if not isinstance(helper, Amendable):
            self.functions.append(helper)
            return len(self.functions) - 1
        helpers = array("q", map(self.helper, helper.helpers))
        machine = helper.machine
        moves = array("q", [number for (state, symbol), following in machine.transitions.items()
                            for number in (state, self.numbers.symbol(symbol), following)])
        number = self.kernel.keep_machine(self.machines, array("q", map(self.shown, helper.shown)), helpers, moves,
                                          array("q", map(self.numbers.choice, machine.outputs)))
        self.given[number] = helper
        return -1 - number

    def named(self, episode: int) -> Shown:
        """The observations of an episode and the right action after each."""
        return (tuple(map(self.numbers.symbols.__getitem__, self.kernel.shown_symbols(self.machines, episode))),
                tuple(map(self.numbers.actions.__getitem__, self.kernel.shown_actions(self.machines, episode))))

    def machine(self, number: int) -> Amendable:
        """The caller's object for a machine of the family."""
        made = self.given.get(number) or self.made.get(number)
        if made is None:
            self.made[number] = made = Amendable.__new__(Amendable)
            made._family, made._number = self, number
        return made


class Amendable:
    """A machine merged from the episodes it was shown, answering histories as a helper does.

    It does not change: ``amended`` gives another. Helpers must answer a history alike whenever they are asked; a
    machine and those amended from it ask each once about a history that was shown.
    """

    _family: _Family
    _number: int

    def __init__(self, shown: Sequence[Shown] = (), helpers: Sequence[Helper] = ()) -> None:
        self._family = family = _Family()
        self.helpers = tuple(helpers)
        numbers = array("q", map(family.helper, self.helpers))
        self._number = family.kernel.merge_machine(family.machines, array("q", map(family.shown, shown)), numbers, family.caller)

    @cached_property
    def shown(self) -> tuple[Shown, ...]:
        """The episodes that the machine is merged from."""
        return tuple(map(self._family.named, self._family.kernel.amended_shown(self._family.machines, self._number)))

    @cached_property
    def helpers(self) -> tuple[Helper, ...]:
        """What a ``Delegate`` of the machine may name: the caller's functions, and parts, which may be amended."""
        return tuple([self._family.functions[number] if number >= 0 else self._family.machine(-1 - number)
                      for number in self._family.kernel.amended_helpers(self._family.machines, self._number)])

    @cached_property
    def machine(self) -> Machine:
        """The machine, whose answers may be ``Delegate``."""
        kernel, machines = self._family.kernel, self._family.machines
        return self._family.numbers.machine(kernel.amended_moves(machines, self._number), kernel.amended_answers(machines, self._number))

    def choice(self, history: Word) -> Any:
        """What the state after a history holds: a fixed action, a ``Delegate``, or ``UNLABELLED``."""
        family = self._family
        number = family.kernel.amended_choice(family.machines, self._number, tuple(history), family.numbers.symbol_numbers)
        return family.numbers.actions[number] if number >= 0 else Delegate(-1 - number)

    def __call__(self, history: Word) -> Any:
        answer = self.choice(history)
        if answer == UNLABELLED:
            raise ValueError("the machine has no answer for this history")
        return self.helpers[answer.helper](history) if isinstance(answer, Delegate) else answer

    @property
    def states(self) -> int:
        """The states of the machine and of every amendable part beneath it."""
        return int(self._family.kernel.amended_states(self._family.machines, self._number))

    def amended(self, episode: Shown) -> Amendable:
        """This machine shown one more episode, with its parts shown what leaves the whole smallest.

        At each judged step where the machine delegates to an amendable part
        that does not give the right action, the part is shown that action
        if the whole then has fewer states than when it is not.
        """
        family = self._family
        return family.machine(family.kernel.machine_shown_more(family.machines, self._number, family.shown(episode), family.caller))


def teach_amendable(start: Start, teacher: Teacher, *, clean: int, max_episodes: int,
                    helpers: Sequence[Helper] = (), max_takeovers: int = UNBOUNDED,
                    learner: Amendable | None = None) -> tuple[Amendable, Taught]:
    """Teach by demonstration until ``clean`` episodes in a row need no takeover, or a limit is reached.

    As ``takeover.teach`` with an immediate teacher who shows the one right
    action, except that the episodes shown are kept and a helper that is an
    ``Amendable`` may be shown the teacher's action where the machine
    delegated to it. A helper that is any other callable is left as it is.

    With ``learner``, one taught before is taught on with its own helpers,
    as after a refusal at admission; the counts returned are of this call.
    """
    if any(type(limit) is not int or limit < 1 for limit in (clean, max_episodes, max_takeovers)):
        raise ValueError("positive limits are required")
    if learner is not None and helpers:
        raise ValueError("a learner taught on keeps its own helpers")
    learner = learner or Amendable(helpers=tuple(helpers))
    family, counts = learner._family, array("q", bytes(32))
    classroom = _Classroom(start, teacher, None, (), None, None)
    classroom.numbers = family.numbers
    number = family.kernel.teach_amended(family.machines, learner._number, min(clean, UNBOUNDED), min(max_episodes, UNBOUNDED),
                                         min(max_takeovers, UNBOUNDED), counts, family.caller, classroom.ask)
    learner = family.machine(number)
    run, takeovers, demonstrated, episodes = counts
    return learner, Taught(learner.machine, run >= clean, takeovers, demonstrated, 0, episodes)
