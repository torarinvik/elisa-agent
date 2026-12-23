"""The native learner of signs against its Python reference: every belief, factor, table, hold and answer."""

from __future__ import annotations

import copy
import hashlib
import random
import sys
from collections.abc import Callable, Hashable, Iterable
from typing import Any

import pytest
from reference.learning.signs import Signed as Reference
from repeated import growth

from nca import native
from nca.learning.signs import Part, Signed, Way

pytestmark = pytest.mark.skipif(native.load("signs") is None, reason="needs the native signs kernel")
Met = tuple[tuple[str, ...], int]
VALUES: tuple[Hashable, ...] = (0, 1, "a", (1, 2), "b", -3, 2.5)


class World:
    """Ways of made-up parts that give made-up values, words that say something of them or not, and random settings."""

    def __init__(self, seed: int, learner: Callable[..., Any]) -> None:
        self.source, self.seed = random.Random(seed), seed
        source = self.source
        self.parts: list[list[Part]] = [[(slot, kind) for kind in range(source.randint(1, 5))]
                                        for slot in ("reads", "says", "echo")[:source.randint(1, 3)]]
        self.values, self.words = VALUES[:source.randint(2, 6)], "uvwxyz"[:source.randint(1, 6)]
        self.most, self.silent = source.randint(1, 10), source.random() < .3
        self.learner = learner(
            self.propose, lambda met: met[0],
            made=(lambda part: [("piece", part[1] % 2), part[0]] if part[0] != "reads" else ()) if source.random() < .5 else None,
            under=(lambda part: ("context", part[1] % 2) if part[0] == "says" else None) if source.random() < .35 else None,
            lead=(lambda part: part[0] == "reads") if source.random() < .5 else None, first=lambda piece: .3 if piece == "echo" else .5,
            hold=source.choice((5.0, 1, (.5, 4.0, 32.0), (1.0, 2.0, 4.0))), rounds=source.choice((8, 3, 1, 0)),
            prior=source.choice((.5, .5, None, .2, 1.0)), sample=source.choice((120, 7, 20)),
            settled=source.choice((1e-3, 0.0, .05)), most=source.choice((40, 8, 4)), unseen=source.choice((1e-6, 1e-3)))

    def propose(self, met: Met) -> Iterable[tuple[Way, Hashable]]:
        chance = random.Random(f"{self.seed}{met[1]}")
        for number in range(chance.randint(0, self.most)):
            way = tuple(chance.choice(parts) for parts in self.parts if chance.random() < .85)
            silent = self.silent and chance.random() < .2
            yield way, None if silent else self.values[(number + met[1] * chance.randrange(3)) % len(self.values)]

    def case(self) -> tuple[Met, Hashable]:
        met = tuple(self.source.choices(self.words, k=self.source.randint(0, 4))), self.source.randrange(200)
        given = [value for _, value in self.propose(met) if value is not None]
        return met, self.source.choice([*given[:1] * 3, *given, None, "none gives this"])

    def asked(self) -> list[object]:
        """What the learner says of a case, and of a part and a sign that it may never have met."""
        learner, shown = self.learner, [*self.source.choices(self.words, k=self.source.randint(0, 3)), "never shown"]
        parts = [part for slot in self.parts for part in slot] + [("reads", 7), ("fresh", 9)]
        part, sign = self.source.choice(parts), self.source.choice(self.words)
        return [learner.table(shown), learner.beliefs(parts, shown), learner.says((tuple(shown), self.source.randrange(260))),
                learner.start(part), learner.share(part), learner.room(part[0]), learner.decides(part[0], sign),
                learner.holds_at(part[0], sign), learner.leans(part, sign), learner.factor(part, sign), learner.foretold(part, sign)]

    def run(self, between: Callable[[Any], Any] = lambda learner: learner) -> list[object]:
        """What it says while it learns, where ``between`` may put another learner in its place at any time."""
        log: list[object] = []
        for _ in range(self.source.randint(1, 4)):
            self.learner = between(self.learner)
            log.append(self.learner.learn([self.case() for _ in range(self.source.choice((0, 1, 3, 8, 25)))]))
            if self.source.random() < .2:
                log.append(self.learner.settle())
            log += [self.learner.hold, self.learner.prior, self.learner.chosen, self.learner.fit()]
            log += [{name: count for name, count in kept.items() if count}
                    for kept in (self.learner.part, self.learner.slot, self.learner.counted, self.learner.context)]
            log += [{slot: set(kinds) for slot, kinds in self.learner.kinds.items() if kinds}, *self.asked()]
            self.learner = between(self.learner)
            log += self.asked()
        return log


def test_random_learners_believe_and_answer_as_the_reference_does() -> None:
    for seed in range(250):
        assert World(seed, Signed).run() == World(seed, Reference).run(), seed


def settled(learner: Any) -> Any:
    """The learner once it shared credit anew, also among the parts that were only asked about."""
    learner.settle()
    return learner


def test_a_part_does_not_inherit_the_share_of_one_that_was_forgotten(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr("nca.learning.signs._MOST_ASKED", 2)
    for seed in range(60):
        assert World(seed, Signed).run(settled) == World(seed, Reference).run(settled), seed


def reopened(learner: Signed[Met]) -> Signed[Met]:
    """The learner saved and opened again, which saves as it was saved."""
    opened = copy.copy(learner)
    assert opened._learner is not learner._learner
    assert opened.__getstate__()["_learner"] == learner.__getstate__()["_learner"]
    return opened


def test_a_learner_that_was_saved_goes_on_as_if_it_had_not_been() -> None:
    for seed in range(250):
        assert World(seed, Signed).run(reopened) == World(seed, Signed).run(), seed


def test_names_met_by_asking_alone_are_forgotten_after_saving_too(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr("nca.learning.signs._MOST_ASKED", 2)
    for seed in range(60):
        assert World(seed, Signed).run(reopened) == World(seed, Signed).run(), seed


def test_a_damaged_learner_is_refused() -> None:
    kernel, source, world = native.required("signs"), random.Random(5), World(9, Signed)
    world.learner.learn([world.case() for _ in range(30)])
    image = world.learner.__getstate__()["_learner"]
    body = image[:-32]

    def refused(damaged: bytes) -> bool:
        try:
            kernel.resumed(damaged)
        except kernel.SavedLearnerError:
            return True
        return False

    assert not refused(image) and refused(b"") and refused(body) and refused(image + b"\0") and refused(image[:-1] + bytes([image[-1] ^ 1]))
    # Numbers that somebody else wrote, under the right digest: refused or read, and never a fault.
    for _ in range(3000):
        at = 8 * source.randrange(len(body) // 8)
        number = source.choice((-1, 0, 1, 2, 7, 1 << 31, 1 << 62, -1 << 63))
        changed = body[:at] + number.to_bytes(8, "little", signed=True) + body[at + 8:]
        refused(changed + hashlib.sha256(changed).digest())
    assert all(refused(body[:cut] + hashlib.sha256(body[:cut]).digest()) for cut in range(0, len(body), 97))


def test_the_belief_in_each_way_offered_is_its_share_of_its_experts() -> None:
    for seed in range(100):
        world = World(seed, Signed)
        world.learner.learn([world.case() for _ in range(20)])
        for _ in range(5):
            (shown, number), _ = world.case()
            proposed = list(world.propose((shown, number)))
            table = world.learner.beliefs(dict.fromkeys(part for way, _ in proposed for part in way), shown)
            assert world.learner.offered(proposed, shown) == world.learner.weighed(*world.learner.gathered(proposed), table)


def test_ways_are_gathered_weighed_and_made_sure_as_the_reference_does() -> None:
    for seed in range(300):
        ours, theirs = World(seed, Signed), World(seed, Reference)
        source = random.Random(seed)
        for _ in range(4):
            proposed = [(way, value if source.random() < .9 else None) for way, value in ours.propose(ours.case()[0])]
            experts, places = ours.learner.gathered(iter(proposed))
            assert (experts, places) == theirs.learner.gathered(proposed), seed
            table = {part: source.random() * source.choice((0, 1, 1)) for way, _ in proposed for part in way if source.random() < .8}
            assert ours.learner.weighed(experts, places, table) == theirs.learner.weighed(experts, places, table), seed
            placed = [place for place in places if place is not None]
            assert ours.learner.sure(experts, placed, table) == theirs.learner.sure(experts, placed, table), seed
            assert [ours.learner.believed(way, table) for way, _ in proposed] == [theirs.learner.believed(way, table) for way, _ in proposed]
    with pytest.raises(TypeError):
        ours.learner.weighed([((), [()])], [(0, "way")], {})
    with pytest.raises(Exception, match="Malformed"):
        ours.learner.weighed([((), [()])], [(0, 1)], {})


def test_asking_changes_nothing_that_is_learned_later() -> None:
    quiet, asked = World(3, Signed), World(3, Signed)
    cases = [quiet.case() for _ in range(40)]
    for world in (quiet, asked):
        world.learner.learn(cases[:20])
        if world is asked:
            world.asked()
        world.learner.learn(cases[20:])
    assert quiet.learner.part == asked.learner.part and quiet.learner.table("uv") == asked.learner.table("uv")


def test_parts_only_asked_about_are_forgotten_and_what_was_learned_stays(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr("nca.learning.signs._MOST_ASKED", 50)
    learner: Signed[int] = Signed(lambda met: [((("reads", met % 2),), met), ((("reads", ("new", met)),), -met - 1)], lambda met: ("odd",) if met % 2 else (),
                                  made=lambda part: (part[1],))
    learner.learn([(met, met) for met in range(12)])
    before = learner.table(("odd",)), learner.share(("reads", 1))
    for met in range(12, 2000):
        assert learner.says(met) == met
    assert len(learner._parts) < 100 and len(learner._pieces) < 100
    assert (learner.table(("odd",)), learner.share(("reads", 1))) == before


def test_a_failing_proposal_teaches_nothing_and_settings_without_a_meaning_are_refused() -> None:
    def propose(met: int) -> list[tuple[Way, int]]:
        if met < 0:
            raise LookupError(met)
        return [((("reads", "it"),), met)]
    learner: Signed[int] = Signed(propose, lambda met: ())
    with pytest.raises(LookupError):
        learner.learn([(1, 1), (-1, 1)])
    assert not learner.part and learner.learn([(1, 1)]) == 1
    for wrong in ({"hold": 0.0}, {"hold": ()}, {"prior": 0.0}, {"prior": 1.5}, {"rounds": -1}, {"unseen": 0.0}, {"sample": 0}):
        with pytest.raises(ValueError, match="must be positive"):
            Signed(propose, lambda met: (), **wrong)  # type: ignore[arg-type]


@pytest.mark.skipif(sys.platform == "win32", reason="reads the process's memory")
def test_sharing_and_choosing_again_and_again_keep_no_memory() -> None:
    learner = """
from nca.learning.signs import Signed
def propose(met):
    return [((("reads", way), ("says", (way, met % 3, value))), value) for way in range(10) for value in range(3) if (met + way + value) % 4]
def learner(hold):
    one = Signed(propose, lambda met: (met % 7, "always", met % 11 + 20), hold=hold, lead=lambda part: part[0] == "reads")
    one.learn([(met, met * 3 % 3) for met in range(100)])
    return one
one = learner(5.0)
"""
    assert growth(learner, "one.settle()", 50, 500) < .1
    assert growth(learner, "learner((1.0, 2.0, 4.0))", 5, 40) < .1
