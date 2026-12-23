"""Learn a machine from a teacher whose takeovers are sometimes later than assumed (THEORY §52.9).

A takeover marks the learner's last action as bad. When the teacher reacted a
step later than assumed, that mark is wrong, and a single wrong mark kept for
good splits a state that should stay whole. So no mark is kept for good. After
every takeover each mark is judged again where the current machine puts it: on
its transition, the state before with the observation read. A mark is believed
while that transition holds enough marks against the action and they outweigh
the times the action stood there (``NCA.believed_mark_outweighs``), or while the
same mark was made repeatedly after exactly the same history. Believed marks
separate histories as in §52.7; the others are ignored until they are repeated.

The learner is fed episodes as they happen, so the teacher may be a person.
The machine is a proposal. Admission needs fresh episodes of its own.
"""

from __future__ import annotations

from array import array
from collections.abc import Sequence
from typing import Any

from nca import native
from nca.learning.state_machine import UNBOUNDED, Machine, Word
from nca.learning.takeover import Numbers


def _kernel() -> Any:
    kernel = native.load("teaching")
    if kernel is None:
        from nca.learning.references import apprentice as reference
        return reference
    return kernel


class Apprentice:
    """A machine taught by takeovers, with every mark of a bad action judged again after each one."""

    def __init__(self, *, unjudged: int = 2, needed: int = 2, share: float = 0.25, rounds: int = 4) -> None:
        """``unjudged`` is how many of the learner's actions, up to the one marked, are not recorded as good.

        A mark is believed once its transition holds ``needed`` marks against
        the action, making up more than ``share`` of the judgements of it
        there. ``rounds`` bounds the judging and merging after one takeover.
        """
        if any(type(count) is not int or count < 1 for count in (unjudged, needed, rounds)) or not 0 <= share < 1:
            raise ValueError("positive counts and a share below one are required")
        self.unjudged, self.needed, self.share, self.rounds = unjudged, needed, share, rounds
        self._native, self._numbers = _kernel(), Numbers()
        self._learner = self._native.apprenticeship(*self._settings)
        self._machine: Machine | None = None

    @property
    def _settings(self) -> tuple[int, int, float, int]:
        return (min(self.unjudged, UNBOUNDED), min(self.needed, UNBOUNDED), float(self.share),
                min(self.rounds, UNBOUNDED))

    @property
    def takeovers(self) -> int:
        """How many episodes the teacher took over."""
        return self._native.apprentice_takeovers(self._learner)

    @property
    def machine(self) -> Machine:
        """The machine as learned so far."""
        if self._machine is None:
            self._machine = self._numbers.machine(self._native.apprentice_moves(self._learner),
                                                  self._native.apprentice_answers(self._learner))
        return self._machine

    def action(self, seen: Word) -> Any:
        """The machine's action after the observations so far, or ``UNLABELLED`` where it has none."""
        return self._numbers.actions[self._native.apprentice_action(self._learner, self._numbers.symbol_numbers,
                                                                    seen)]

    def taken_over(self, seen: Word, played: Sequence[Any], shown: Sequence[Any | None], *, asked: bool = False,
                   late: int = 0) -> None:
        """Learn from an episode the teacher took over.

        The learner's actions ``played`` answered the first observations of
        ``seen`` and the teacher's actions ``shown`` the rest. A ``None`` among
        the shown actions is a step the teacher did not show, and it is left
        unjudged. With ``asked`` the learner had no action and requested the
        takeover, so nothing is marked bad. Otherwise the action marked is the
        one ``late`` actions before the learner's last: the teacher's reaction
        time, in steps.
        """
        if len(played) + len(shown) != len(seen) or type(late) is not int or late < 0:
            raise ValueError("every observation is answered once, and the teacher's lateness is a count")
        symbols = array("q", [self._numbers.symbol(symbol) for symbol in seen])
        actions = array("q", [self._numbers.action(action) for action in played])
        actions.extend([-1 if action is None else self._numbers.action(action) for action in shown])
        self._machine = None
        self._native.taken_over(self._learner, symbols, actions, len(played), asked, min(late, UNBOUNDED))

    def __getstate__(self) -> dict[str, Any]:
        return {"unjudged": self.unjudged, "needed": self.needed, "share": self.share, "rounds": self.rounds,
                "symbols": self._numbers.symbols, "actions": self._numbers.actions,
                "learned": array("q", self._native.write_apprenticeship(self._learner))}

    def __setstate__(self, state: dict[str, Any]) -> None:
        if "learned" not in state:
            state = _renumbered(state)
        self.unjudged, self.needed, self.share, self.rounds = (state[name] for name in
                                                               ("unjudged", "needed", "share", "rounds"))
        self._native, self._numbers = _kernel(), Numbers(state["symbols"], state["actions"])
        self._learner = self._native.apprenticeship(*self._settings)
        self._native.read_apprenticeship(self._learner, state["learned"])
        self._machine = None


def _renumbered(state: dict[str, Any]) -> dict[str, Any]:
    """The state of an apprentice saved when it kept its histories itself, as it is saved now."""
    numbers = Numbers()
    nodes: dict[Word, int] = {(): 0}
    learned = array("q", [state["takeovers"], len(state["_episodes"])])
    for seen in state["_episodes"]:
        learned.append(len(seen))
        learned.extend([numbers.symbol(symbol) for symbol in seen])
        for step in range(len(seen)):
            nodes.setdefault(seen[:step + 1], len(nodes))
    for judgements, believed in ((state["_good"], None), (state["_marks"], state["_believed"])):
        kept = [(nodes[history], numbers.action(action), count, action in (believed or {}).get(history, ()))
                for history, counts in judgements.items() for action, count in counts.items()]
        learned.append(len(kept))
        for *judgement, held in kept:
            learned.extend(judgement if believed is None else [*judgement, held])
    return {**{name: state[name] for name in ("unjudged", "needed", "share", "rounds")},
            "symbols": numbers.symbols, "actions": numbers.actions, "learned": learned}
