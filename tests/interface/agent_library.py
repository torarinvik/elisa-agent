"""The learner of the core's C library, called as ``elisa_agent.h`` declares it."""

import ctypes
from collections.abc import Mapping, Sequence
from enum import IntEnum
from pathlib import Path
from typing import NamedTuple, Self


class Status(IntEnum):
    """What a call answers where it does not do what was asked."""

    SHAPE = 20
    SETTING = 23
    UNKNOWN = 80
    FULL = 81
    EVIDENCE = 82
    FEW = 83
    UNAVAILABLE = 84
    RESPONSE = 85
    DAMAGED = 86
    SMALL = 87


class Refusal(ValueError):
    """A call that failed, matched by the name of its status."""


class RouteState(NamedTuple):
    """A route's version and cases, then its losses and wins in the last gate that changed it, against the trusted
    version and against the one current then."""

    version: int
    evidence: int
    experience: int
    losses: int
    wins: int
    current_losses: int
    current_wins: int


def _numbers(values: Sequence[int]) -> tuple[object, ctypes.c_size_t]:
    return (ctypes.c_int64 * len(values))(*values), ctypes.c_size_t(len(values))


def _bytes(value: bytes) -> tuple[bytes, ctypes.c_size_t]:
    return value, ctypes.c_size_t(len(value))


class Learner:
    """A learner in a loaded library, closed with this object."""

    def __init__(self, library: ctypes.CDLL, answer_bytes: int, case_bytes: int, confidence: float = 0.0,
                 screening: float = 0.05, *, image: bytes | None = None) -> None:
        self._library, self._answer_bytes, self._handle, self._routes = library, answer_bytes, ctypes.c_size_t(), 0
        opened = (ctypes.byref(self._handle), ctypes.c_size_t(1))
        if image is None:
            self._call("open", ctypes.c_int64(answer_bytes), ctypes.c_int64(case_bytes), ctypes.c_double(confidence),
                       ctypes.c_double(screening), *opened)
        else:
            self._call("resume", *_bytes(image), *opened)

    def __del__(self) -> None:
        self._library.elisa_agent_learner_close(self._handle)

    def _call(self, name: str, *arguments: object) -> None:
        status = getattr(self._library, f"elisa_agent_learner_{name}")(*arguments)
        if status:
            raise Refusal(Status(status).name)

    def _counted(self, count: int, name: str, *arguments: object) -> list[int]:
        counts = (ctypes.c_int64 * count)()
        self._call(name, self._handle, *arguments, counts, ctypes.c_size_t(count))
        return list(counts)

    def library(self, path: Path, *, fits: bool = False) -> int:
        return self._counted(1, "library", str(path).encode(), ctypes.c_uint32(fits))[0]

    def route(self, version: int, *, judge: int | None = None) -> int:
        self._routes += 1
        return self._counted(1, "route", ctypes.c_int64(version), ctypes.c_int64(-1 if judge is None else judge))[0]

    def record(self, route: int, input: bytes, label: bytes, *, passed: bool | None = None) -> int:
        standing = -1 if passed is None else int(passed)
        return self._counted(1, "record", ctypes.c_int64(route), *_bytes(input), *_bytes(label), ctypes.c_int32(standing))[0]

    def screen(self, route: int, count: int, tolerance: float) -> tuple[bool, int, int]:
        """Whether the cases refute every fixed rule, their contradictions, and how many refute one or -1."""
        refuted, pairs, threshold = self._counted(3, "screen", ctypes.c_int64(route), ctypes.c_int64(count),
                                                  ctypes.c_double(tolerance))
        return bool(refuted), pairs, threshold

    def gate(self, candidates: Mapping[int, int], *, max_losses: int = 0, install: bool = False) -> tuple[bool, int, int]:
        """Whether the candidates pass, the cases replayed and the calls made."""
        accepted, cases, calls = self._counted(3, "gate", *_numbers([*candidates]), *_numbers([*candidates.values()]),
                                               ctypes.c_int64(max_losses), ctypes.c_uint32(install))
        return bool(accepted), cases, calls

    def consolidate(self, route: int, fitter: int, cases: Sequence[int] = ()) -> list[int]:
        """1 if installed, 0 if refused or -1 if declined, the version, its examples, and the gate's cases and calls."""
        return self._counted(5, "consolidate", ctypes.c_int64(route), ctypes.c_int64(fitter), *_numbers(cases), ctypes.c_int64(0))

    def evict(self, cases: Sequence[int], *, needed: int = -1, forced: bool = False) -> tuple[list[int], list[int]]:
        """The cases removed, the bytes freed and the named evidence kept, then the evidence each route lost."""
        counts, lost = (ctypes.c_int64 * 3)(), (ctypes.c_int64 * self._routes)()
        self._call("evict", self._handle, *_numbers(cases), ctypes.c_int64(needed), ctypes.c_uint32(forced), counts,
                   ctypes.c_size_t(3), lost, ctypes.c_size_t(self._routes))
        return list(counts), list(lost)

    def answer(self, route: int, input: bytes) -> bytes:
        output = ctypes.create_string_buffer(self._answer_bytes)
        size, = self._counted(1, "answer", ctypes.c_int64(route), *_bytes(input), output, ctypes.c_size_t(self._answer_bytes))
        return output.raw[:size]

    def state(self, route: int) -> RouteState:
        return RouteState(*self._counted(7, "route_state", ctypes.c_int64(route)))

    def save(self) -> bytes:
        size = ctypes.c_int64()
        asked = (ctypes.byref(size), ctypes.c_size_t(1))
        try:
            self._call("save", self._handle, None, ctypes.c_size_t(0), *asked)
        except Refusal as refusal:
            if str(refusal) != Status.SMALL.name:
                raise
        image = ctypes.create_string_buffer(size.value)
        self._call("save", self._handle, image, ctypes.c_size_t(size.value), *asked)
        return image.raw

    def resumed(self) -> Self:
        """This learner as its image gives it back."""
        learner = type(self)(self._library, self._answer_bytes, 0, image=self.save())
        learner._routes = self._routes
        return learner
