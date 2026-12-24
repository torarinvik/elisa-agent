"""Objects whose settings and work are held in a native kernel."""

from __future__ import annotations

from collections import OrderedDict
from collections.abc import Mapping
from copy import deepcopy
from functools import cache, lru_cache
from inspect import getattr_static
from typing import Any, ClassVar, NoReturn, TypeVar

__all__ = ["Held", "Reported", "check_methods", "stated", "states"]

K = TypeVar("K")
V = TypeVar("V")

_NONE: frozenset[str] = frozenset()
_NOTHING: Mapping[str, object] = {}


def check_methods(given: object, kind: type, *names: str) -> None:
    """Refuse an object that has methods of its own in place of those of its ``kind``, for a caller whose kernel does
    their work without asking the object."""
    replaced = [name for name in names if getattr_static(given, name, None) is not getattr_static(kind, name)]
    if replaced:
        raise TypeError(f"{type(given).__name__} replaces {', '.join(replaced)} of {kind.__name__}, which the kernel does not ask for")


class Held:
    """An object that a native kernel works for: it takes the settings when the object is made and does the work itself.

    A class names two kinds of attributes in its header. Its ``settled`` fields were taken at the start, so that a new
    value would not reach the kernel. Its ``decided`` methods have their work done in the kernel, which does not ask an
    object for them, so that another method of that name would be asked by some callers and not by others. Both are
    therefore refused: a second value for a settled field and a method set on an object with ``AttributeError``, and a
    subclass that replaces a decided method with ``TypeError``. A subclass that does the work anew itself says so by
    naming the method in its own header. What is restored from a saved state is not refused.
    """

    __slots__ = ()
    _settled: ClassVar[frozenset[str]] = frozenset()
    _decided: ClassVar[dict[str, Any]] = {}

    def __init_subclass__(cls, *, settled: tuple[str, ...] = (), decided: tuple[str, ...] = (), **further: Any) -> None:
        super().__init_subclass__(**further)
        replaced = [name for name, method in cls._decided.items()
                    if name not in decided and getattr_static(cls, name, None) is not method]
        if replaced:
            raise TypeError(f"{cls.__name__} replaces {', '.join(replaced)}, which the kernel works out without asking the object")
        cls._settled = cls._settled.union(settled)
        cls._decided = cls._decided | {name: getattr_static(cls, name, None) for name in decided}

    def __setattr__(self, name: str, value: object) -> None:
        if name in self._decided:
            raise AttributeError(f"{name} of {type(self).__name__} is worked out in the kernel, which does not ask the object for it")
        if name in self._settled and name in vars(self):
            raise AttributeError(f"{name} of {type(self).__name__} is settled when the object is made: make a new one to change it")
        super().__setattr__(name, value)


@lru_cache(maxsize=256)
def _stated_by(kind: type, base: type) -> frozenset[str]:
    return frozenset(name for name in _methods_of(base) if getattr(kind, name, None) is not getattr(base, name))


@cache
def _methods_of(base: type) -> frozenset[str]:
    return frozenset(name for name in vars(base) if not name.startswith("_"))


def stated(own: object, base: type) -> frozenset[str]:
    """Which methods of ``base`` an object states itself, in its class or as attributes of its own, for a caller
    who then asks the object where a kernel would do the work otherwise."""
    methods = _methods_of(base)
    by_class = _NONE if type(own) is base else _stated_by(type(own), base)
    given = getattr(own, "__dict__", _NOTHING)
    return by_class if methods.isdisjoint(given) else by_class | methods.intersection(given)


def states(own: object, base: type, *names: str) -> bool:
    """Whether an object states one of these methods itself."""
    return not stated(own, base).isdisjoint(names)


def _refused(self: object, *_: object, **__: object) -> NoReturn:
    raise TypeError("this is a report of what the kernel holds, which a change here would not reach: change a copy, dict(...)")


class Reported(dict[K, V]):
    """What a kernel holds, as a dictionary to read. A change is refused, since the kernel would not hear of it. A copy is
    a plain dictionary, and a pickled one an ordered one."""

    __slots__ = ()
    __setitem__ = __delitem__ = __ior__ = _refused  # type: ignore[assignment]
    clear = pop = popitem = setdefault = update = _refused  # type: ignore[assignment]

    def __copy__(self) -> dict[K, V]:
        return dict(self)

    def __deepcopy__(self, copied: dict[int, Any]) -> dict[K, V]:
        return deepcopy(dict(self), copied)

    def __reduce__(self) -> tuple[Any, ...]:
        # Torch, which loads no unknown types, takes an ordered dictionary.
        return OrderedDict, (), None, None, iter(self.items())
