"""Askers of classes that state something of their own are asked for it, as the frame did that was in Python (§76.13 to §76.23)."""
from __future__ import annotations

from collections import Counter
from collections.abc import Hashable, Iterable
from types import SimpleNamespace
from typing import Any

import numpy as np
import pytest
from reference import asking as reference
from test_native_asking import REQUESTS, lived

from nca import asking, native
from nca.asking import Askings, Learning, Promise, Standing, Sureness, Trust, Unsure, Worth
from nca.memory.working import WorkingMemory

pytestmark = pytest.mark.skipif(native.load("asking") is None, reason="needs the native asking kernel")

STATED = ["Worth.offer", "Worth.answer", "Worth.of", "Worth.had", "Worth.charged", "Learning.untried", "Learning.made", "Learning.worth",
          "Learning.begun", "Askings.note", "Askings.judged", "Askings.seen", "Askings.visits", "Sureness.note", "Sureness.power",
          "Sureness.reading", "Trust.note", "Trust.chances", "Trust.fit", "Trust.tossed", "Promise.begun", "Promise.holds", "Promise.void"]


def owned(module: Any, stated: Iterable[str], calls: list[str]) -> Any:
    """The classes of a module, where each method named says something else than the class it is of, and says that it was called."""
    def share(name: str, given: float) -> float:
        calls.append(name)
        return 0.8 * given + 0.05

    class OwnWorth(module.Worth):  # type: ignore[misc]
        def offer(self, place: Hashable, chance: float, open: Iterable[Hashable]) -> tuple[float, Hashable] | None:  # noqa: A002
            calls.append(f"offer {place} {[*open]}")
            offer = super().offer(place, chance, open)
            return (0.9, next(iter(open))) if offer is None and open and chance < 0.4 else offer

        def answer(self, place: Hashable, chance: float) -> float:
            return share(f"answer {place}", super().answer(place, chance))

        def of(self, place: Hashable, chance: float, asking: Hashable) -> float | None:
            worth = super().of(place, chance, asking)
            return worth if worth is None else share(f"of {place} {asking}", worth)

        def had(self, place: Hashable, chance: float) -> float:
            return share(f"had {place}", chance)

        def charged(self, asking: Hashable) -> float:
            return share(f"charged {asking}", super().charged(asking))

    class OwnLearning(module.Learning):  # type: ignore[misc]
        def untried(self, place: Hashable, chance: float, asking: Hashable) -> bool:
            calls.append(f"untried {place} {asking}")
            return bool(super().untried(place, chance, asking)) and asking != "again"

        def made(self, asking: Hashable) -> None:
            calls.append(f"made {asking}")
            super().made(asking)
            super().made(asking)

        def begun(self) -> None:
            calls.append("begun")
            super().begun()

        @property
        def worth(self) -> Any:
            return classes.Worth(self.askings, 0.03)

    class OwnAskings(module.Askings):  # type: ignore[misc]
        def note(self, place: Hashable, chance: Any, asking: Hashable, then: Hashable, after: Any) -> None:
            super().note(place, chance, asking, then, share(f"note {place} {asking} {then}", after))

        def judged(self, place: Hashable, chance: float, paid: float) -> None:
            super().judged(place, chance, share(f"judged {place}", paid))

        def seen(self, place: Hashable, chance: float, asking: Hashable) -> float:
            return share(f"seen {place} {asking}", super().seen(place, chance, asking))

        def visits(self, place: Hashable, chance: float) -> float:
            return 4.0 * share(f"visits {place}", super().visits(place, chance))

    class OwnSureness(module.Sureness):  # type: ignore[misc]
        def note(self, before: float, after: float) -> None:
            super().note(before, share("follow", after))

        def power(self) -> float:
            return share("power", super().power())

        def reading(self) -> Any:
            calls.append("reading")
            return lambda stated: 0.5 * np.asarray(stated) + 0.25

    class OwnTrust(module.Trust):  # type: ignore[misc]
        def note(self, said: Any, named: int) -> None:
            calls.append(f"named {named}")
            super().note(said, (named + 1) % 3)

        def chances(self, said: Any) -> list[float]:
            calls.append(f"chances {[*said]}")
            return list(super().chances(said))[::-1]

        def fit(self) -> None:
            calls.append("fit")
            if len(self.named) % 2:
                super().fit()

        def tossed(self) -> bool:
            calls.append("tossed")
            return True

    class OwnPromise(module.Promise):  # type: ignore[misc]
        def begun(self, promised: float) -> None:
            super().begun(share("promised", promised))

        def holds(self, held: float) -> None:
            super().holds(share("holds", held))

        def void(self) -> None:
            calls.append("void")

    classes = SimpleNamespace(Unsure=module.Unsure, **{name: getattr(module, name) for name in ("Worth", "Learning", "Askings", "Sureness", "Trust", "Promise")})
    for own in (OwnWorth, OwnLearning, OwnAskings, OwnSureness, OwnTrust, OwnPromise):
        name = own.__name__.removeprefix("Own")
        members = {key: value for key, value in vars(own).items() if f"{name}.{key}" in stated}
        for key in [key for key in vars(own) if key in {one.partition(".")[2] for one in STATED} and key not in members]:
            delattr(own, key)
        setattr(classes, name, own if members else getattr(module, name))
    return classes


@pytest.mark.parametrize("stated", [(name, *(["Learning.worth"] if name.startswith("Worth") else [])) for name in STATED] + [tuple(STATED)],
                         ids=lambda names: names[0] if len(names) < 3 else "all")
def test_what_a_class_states_is_asked_for_as_before(stated: tuple[str, ...]) -> None:
    ever: Counter[str] = Counter()
    for seed in range(10):
        calls: list[str] = []
        before: list[str] = []
        (exact, near), (expected, close) = lived(owned(asking, stated, calls), seed), lived(owned(reference, stated, before), seed)
        assert exact == expected and near == pytest.approx(close, abs=1e-9)
        # What an asking is charged is asked once for each, and was for each place where it was recorded.
        for told in (calls, before):
            told[:] = [*(call for call in told if not call.startswith("charged")), *sorted({call for call in told if call.startswith("charged")})]
        assert Counter(calls) == Counter(before)
        ever.update(calls)
    assert ever or stated == ("Learning.worth",)


class Coin:
    """An inquiry whose answer is even until it has looked."""

    def __init__(self) -> None:
        self.looked = False

    def standing(self) -> Standing:
        asking = {} if self.looked else {"look": REQUESTS["closely"], "guess": REQUESTS["again"]}
        return Standing([1.0, 0.0] if self.looked else [0.5, 0.5], self.looked, asking)

    def take(self, asking: Hashable, answer: object) -> None:
        self.looked = True


def decided(worth: Any, promise: Promise | None = None, looks: int = 1) -> list[object]:
    unsure, memory = Unsure(Coin(), worth, promise=promise), WorkingMemory({})
    for _ in range(looks):
        opinion = unsure.think(memory)
        memory.scratch.note(REQUESTS["closely"].type_id, 1)
    return [*zip(opinion.hypotheses, opinion.chances, strict=True)]


def test_a_worth_of_ones_own_has_its_asking_made() -> None:
    """The record is empty, so by itself it offers nothing."""
    class Known(Worth):
        def offer(self, place: Hashable, chance: float, open: Iterable[Hashable]) -> tuple[float, Hashable] | None:  # noqa: A002
            return (0.9, "look") if "look" in open else None

    assert decided(Worth(Askings(4), 0.1)) == [(0, 0.5), (1, 0.5)]
    assert decided(Known(Askings(4), 0.1)) == [(0, 0.5), (1, 0.5), (REQUESTS["closely"], 0.9)]
    assert decided(Known(Askings(4), 0.1), looks=2) == [(0, 1.0), (1, 0.0)]
    # A method given to one object, and an object of another class that has the methods asked for, count as well.
    given = Worth(Askings(4), 0.1)
    given.offer = lambda place, chance, open: (0.7, "guess")  # type: ignore[method-assign]
    assert decided(given)[-1] == (REQUESTS["again"], 0.7)
    other = SimpleNamespace(read=None, offer=lambda place, chance, open: (0.8, "look"), answer=lambda place, chance: chance)
    assert decided(other)[-1] == (REQUESTS["closely"], 0.8)


def test_what_is_had_follows_the_worth_that_a_class_states() -> None:
    class Dear(Worth):
        def of(self, place: Hashable, chance: float, asking: Hashable) -> float | None:
            return {"look": 0.9, "guess": 0.6}.get(asking)  # type: ignore[call-overload]

    askings = Askings(4)
    askings.note("start", 0.5, "guess", "end", 0.99)
    askings.note("start", 0.5, "look", "end", 0.3)
    worth, plain = Dear(askings, 0.0), Worth(askings, 0.0)
    assert plain.offer("start", 0.5, ["look", "guess"]) == (0.875, "guess") and plain.had("start", 0.5) == 0.875
    assert worth.offer("start", 0.5, ["guess", "look"]) == (0.9, "look")
    assert worth.had("start", 0.5) == 0.375  # what the record has the look paid, which the rule would now take

    class Unheard(Worth):
        def offer(self, place: Hashable, chance: float, open: Iterable[Hashable]) -> tuple[float, Hashable] | None:  # noqa: A002
            return 0.9, "unheard of"

    with pytest.raises(ValueError, match="recorded there"):
        Unheard(askings, 0.0).had("start", 0.5)
    with pytest.raises(ValueError, match="must be open"):
        decided(Unheard(Askings(4), 0.0))


def test_an_error_of_a_class_is_raised_as_it_is() -> None:
    class Broken(Worth):
        def offer(self, place: Hashable, chance: float, open: Iterable[Hashable]) -> tuple[float, Hashable] | None:  # noqa: A002
            raise LookupError("no offer")

        def of(self, place: Hashable, chance: float, asking: Hashable) -> float | None:
            raise LookupError("no worth")

    with pytest.raises(LookupError, match="no offer"):
        decided(Broken(Askings(4), 0.0))
    with pytest.raises(LookupError, match="no worth"):
        Worth.offer(Broken(Askings(4), 0.0), "start", 0.5, ["look"])


@pytest.mark.parametrize(("base", "name"), [(Askings, "band"), (Askings, "noted"), (Askings, "counts"), (Askings, "answers"),
                                            (Learning, "price"), (Sureness, "drift"), (Sureness, "before"), (Sureness, "after"), (Trust, "named")])
def test_a_class_that_would_not_be_asked_is_refused(base: type, name: str) -> None:
    with pytest.raises(TypeError, match=f"Own replaces {name}"):
        type("Own", (base,), {name: lambda self: None})


@pytest.mark.parametrize("name", ["weights", "learns"])
def test_a_trust_with_weights_of_its_own_is_refused_when_it_is_made(name: str) -> None:
    with pytest.raises(TypeError, match=f"Own replaces {name}"):
        type("Own", (Trust,), {name: None})("namer", 0.9)


def test_what_a_worth_was_worked_out_with_is_not_changed_in_silence() -> None:
    worth = Worth(Askings(4), 0.1)
    for name, value in dict(bands=5, charge=0.2, price={}, pull=1.0, read=None, told=2.0).items():
        with pytest.raises(AttributeError, match="is settled"):
            setattr(worth, name, value)
