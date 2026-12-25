"""The world of tests/learning/inquiry/inquiry_world.elisa in Python, and guesses drawn as the native learner draws them."""

from collections.abc import Sequence
from random import Random

Situation = tuple[int, ...]


def read(situation: Situation, probe: int) -> int:
    return situation[probe]


MASK = (1 << 64) - 1


def mixed(state: int) -> int:
    """SplitMix64's finaliser, as the native learner and the world in Elisa compute it."""
    state = (state + 0x9E3779B97F4A7C15) & MASK
    state = ((state ^ (state >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    state = ((state ^ (state >> 27)) * 0x94D049BB133111EB) & MASK
    return state ^ (state >> 31)


def world_reading(step: int, offer: int, probe: int) -> int:
    return mixed((step * 1000003 + offer * 101 + probe) & MASK) % 4


def world_good(step: int, offer: int) -> bool:
    return world_reading(step, offer, 1) < 2 or (offer == 2 and world_reading(step, offer, 3) == world_reading(step, offer, 4))


class SplitMixGuesses(Random):
    """Guesses drawn as the native learner draws them."""

    def __init__(self, seed: int) -> None:
        super().__init__(seed)
        self.state = seed

    def choice(self, kept: Sequence[int]) -> int:  # type: ignore[override]
        self.state = mixed(self.state)
        return kept[self.state % len(kept)]
