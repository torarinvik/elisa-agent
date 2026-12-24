"""Type terms, canonical syntax, substitution, matching and unification."""
from __future__ import annotations

import functools
import re
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from typing import Any, NamedTuple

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


def _asked(question: str, *arguments: Any) -> Any:
    """What the native kernel of types answers; ``ValueError`` for a text that is no type."""
    kernel = required("contracts")
    try:
        return getattr(kernel, question)(*arguments)
    except kernel.TypeTextError as error:
        raise ValueError(f"malformed type among {arguments!r}") from error


class ScopedName(NamedTuple):
    """Internal variable identity, disjoint from names parsed from contracts."""

    name: str
    scope: int

VarName = str | ScopedName


@dataclass(frozen=True)
class Var:
    """A type variable."""

    name: VarName


@dataclass(frozen=True)
class App:
    """A constructor applied to argument types; a constant has none."""

    name: str
    args: tuple[Term, ...] = ()


Term = Var | App
"""A type term (THEORY §1.1)."""

_TOKEN = re.compile(r"[^\[\],]+|[\[\],]")


@functools.lru_cache(maxsize=65536)
def parse_type(type_id: TypeId) -> Term:
    """The term ``type_id`` denotes; ``ValueError`` if it is not well formed."""
    tokens = _TOKEN.findall(canonical_type(type_id))

    def term(i: int) -> tuple[Term, int]:
        name, args = tokens[i], []
        if name.startswith("?"):
            return Var(name[1:]), i + 1
        i += 1
        while i < len(tokens) and tokens[i] == ("," if args else "["):
            arg, i = term(i + 1)
            args.append(arg)
        return App(name, tuple(args)), i + bool(args)

    return term(0)[0]


def format_type(term: Term) -> TypeId:
    """The canonical text form of ``term``."""
    if isinstance(term, Var):
        if isinstance(term.name, ScopedName):
            raise ValueError("cannot serialize an unresolved scoped variable")
        return f"?{term.name}"
    if not term.args:
        return term.name
    return f"{term.name}[{','.join(format_type(a) for a in term.args)}]"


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


def type_variables(term: Term) -> frozenset[VarName]:
    """The variables occurring in ``term``."""
    if isinstance(term, Var):
        return frozenset((term.name,))
    if not term.args:
        return frozenset()
    return frozenset().union(*(type_variables(a) for a in term.args))


def substitute(term: Term, binding: Mapping[VarName, Term]) -> Term:
    """``term`` with each bound variable replaced (THEORY §1.2)."""
    if isinstance(term, Var):
        return binding.get(term.name, term)
    if not term.args:
        return term
    return App(term.name, tuple(substitute(a, binding) for a in term.args))


def match_type(pattern: Term, ground: Term, binding: dict[VarName, Term]) -> bool:
    """Extend ``binding`` so that ``pattern`` instantiates to ``ground``; ``False``
    if no extension does. On success the bound variables are exactly those of
    ``pattern`` not bound before (THEORY §2.1)."""
    if isinstance(pattern, Var):
        bound = binding.setdefault(pattern.name, ground)
        return bound == ground
    return (isinstance(ground, App) and pattern.name == ground.name
            and len(pattern.args) == len(ground.args)
            and all(match_type(p, g, binding) for p, g in zip(pattern.args, ground.args)))


def resolve(term: Term, binding: Mapping[VarName, Term]) -> Term:
    """``term`` under a binding whose bound terms may mention bound variables:
    substitute until no bound variable remains."""
    if isinstance(term, Var):
        bound = binding.get(term.name)
        return term if bound is None else resolve(bound, binding)
    if not term.args:
        return term
    args = tuple(resolve(a, binding) for a in term.args)
    return term if args == term.args else App(term.name, args)


def unify(left: Term, right: Term, binding: dict[VarName, Term]) -> bool:
    """Extend ``binding`` to a most general unifier of ``left`` and ``right``
    (THEORY §2.2); ``False`` if none exists. ``binding`` may be partly extended
    on failure, so callers pass a copy they can discard."""
    left, right = resolve(left, binding), resolve(right, binding)
    if isinstance(left, Var) or isinstance(right, Var):
        if left == right:
            return True
        var, term = (left, right) if isinstance(left, Var) else (right, left)
        assert isinstance(var, Var)
        if var.name in type_variables(term):
            return False
        binding[var.name] = term
        return True
    return (left.name == right.name and len(left.args) == len(right.args)
            and all(unify(a, b, binding) for a, b in zip(left.args, right.args)))


Binding = tuple[tuple[str, TypeId], ...]
"""A substitution, as its variables (sorted) and the types bound to them."""


def variables_of(*type_ids: TypeId) -> frozenset[str]:
    """The variables occurring in the types; empty when they are ground."""
    return frozenset(name.decode() for name in _asked("variables", type_ids))


def applied_type(constructor: str, *arguments: TypeId) -> TypeId:
    """The type that ``constructor`` builds from ``arguments``."""
    return _asked("applied", constructor, arguments).decode()


def seq_type(element: TypeId) -> TypeId:
    """The type of finite sequences of ``element``."""
    return applied_type("seq", element)


def elem_type(type_id: TypeId) -> TypeId | None:
    """The element type if ``type_id`` is a sequence type, else ``None``."""
    return _asked("element", type_id).decode() or None
