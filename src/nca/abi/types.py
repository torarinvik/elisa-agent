"""Types as texts, and what Elisa answers about them (``public/planning/type_texts.elisa``)."""
from __future__ import annotations

from collections.abc import Iterable
from typing import Any

from nca.native import required

TypeId = str
"""A semantic type in its canonical text form (THEORY §1.1): a constructor
name, optionally applied to argument types, as in ``"image.rgb.v1"``
or ``"seq[image.rgb.v1]"``. Names carry their namespace and version, or
are the ``sha256:`` reference of a constructor object (§29.1). Variables
(``"?a"``) stand for any type.

Two values are compatible only if their type ids are equal; byte shape alone
never implies compatibility. Conversions between types are modules.

A type is ``name``, ``?variable`` or ``name[type,...]``, without spaces and with
at most 256 brackets open at once.
"""

Binding = tuple[tuple[str, TypeId], ...]
"""A substitution, as its variables (sorted) and the types bound to them."""


def _asked(question: str, *arguments: Any) -> Any:
    """What the native kernel of types answers; ``ValueError`` for a text that is no type."""
    kernel = required("contracts")
    try:
        return getattr(kernel, question)(*arguments)
    except kernel.TypeTextError as error:
        problem = {"Large": "too large a type from", "Open": "a variable where none may be, among"}.get(error.variant, "malformed type among")
        raise ValueError(f"{problem} {arguments!r}") from error


def _parted(binding: Binding) -> tuple[tuple[str, ...], tuple[TypeId, ...]]:
    """The variables of a binding and what they stand for."""
    return tuple(zip(*binding)) or ((), ())


def _bound(found: Any) -> Binding | None:
    texts = [text.decode() for text in found["texts"]]
    return tuple(zip(texts[::2], texts[1::2])) if found["fit"] else None


def canonical_type(type_id: TypeId) -> TypeId:
    """``type_id`` itself; ``ValueError`` if it is not a type in its one form."""
    require_types((type_id,))
    return type_id


def require_types(type_ids: Iterable[TypeId]) -> None:
    """``ValueError`` for the first of ``type_ids`` that is not a type in its canonical form."""
    texts = list(type_ids)
    malformed = required("contracts").first_malformed(texts)
    if malformed >= 0:
        raise ValueError(f"{texts[malformed]!r} is not a type in canonical form")


def variables_of(*type_ids: TypeId) -> frozenset[str]:
    """The variables occurring in the types; empty when they are ground."""
    return frozenset(name.decode() for name in _asked("variables", type_ids))


def type_parts(type_id: TypeId) -> tuple[str, ...]:
    """The constructor's name and then its arguments. A variable, with its question mark, stands alone."""
    return tuple(part.decode() for part in _asked("parts", type_id))


def applied_type(constructor: str, *arguments: TypeId) -> TypeId:
    """The type that ``constructor`` builds from ``arguments``."""
    return _asked("applied", constructor, arguments).decode()


def seq_type(element: TypeId) -> TypeId:
    """The type of finite sequences of ``element``."""
    return applied_type("seq", element)


def elem_type(type_id: TypeId) -> TypeId | None:
    """The element type if ``type_id`` is a sequence type, else ``None``."""
    return _asked("element", type_id).decode() or None


def substitute(type_ids: Iterable[TypeId], binding: Binding) -> tuple[TypeId, ...]:
    """The types with each bound variable replaced (THEORY §1.2)."""
    return tuple(text.decode() for text in _asked("instances", tuple(type_ids), *_parted(binding)))


def rename_apart(type_ids: Iterable[TypeId], scope: int) -> tuple[TypeId, ...]:
    """The types with every variable ``?a`` as ``?a:7`` where ``scope`` is 7. Types renamed in different scopes have no
    variable in common, nor has any with a type whose own names do not end in a colon and a number."""
    return tuple(text.decode() for text in _asked("renamed", tuple(type_ids), scope))


def match_type(pattern: TypeId, ground: TypeId, binding: Binding = ()) -> Binding | None:
    """``binding`` extended so that ``pattern`` instantiates to ``ground``, or ``None`` if no extension does
    (THEORY §2.1)."""
    return _bound(_asked("matched", pattern, ground, *_parted(binding)))


def unify(left: TypeId, right: TypeId, binding: Binding = ()) -> Binding | None:
    """``binding`` extended to a most general unifier of ``left`` and ``right`` (THEORY §2.2), or ``None`` if there is
    none. No bound variable is left in the types that others are bound to."""
    return _bound(_asked("unified", left, right, *_parted(binding)))
