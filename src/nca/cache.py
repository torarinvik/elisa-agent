"""Results of pure experts, keyed by content (THEORY §28.5).

A pure expert (declared effects: the empty set) with a content identity is a
function of its inputs, so the output of one invocation is a fact about the
pair (expert, inputs) that any later invocation may reuse (``NCA.cache_lookup_correct``).
``value_digest`` gives inputs a content digest when their type has a
canonical encoding; inputs without one, and experts that are not declared
pure or have no identity, are never cached.

An optional ``cache_identity`` overrides the binding identity for execution
contexts that can select different behavior. It must identify fixed behavior
and resource configuration; setting it to None disables caching for that context.
Checks name the effective cache identity; a binding-level refutation disables
every context of that binding.

Cached outputs are shared, so consumers must not mutate the values they
receive, which pure experts already guarantee for their inputs.

A purity declaration is checked where the cache is read (§32.3): with
``check_rate`` q, a hit is recomputed and compared with the stored output.
A mismatch refutes the expert, whose entries are dropped and which is never
cached again; ``checks`` records each expert's checks and mismatches.
"""

from __future__ import annotations

from collections.abc import Collection, Mapping
from dataclasses import dataclass
from itertools import compress
from typing import Any

from nca import native
from nca.abi import Choice
from nca.held import Held, Reported

# How NumPy names what the letters of the buffer protocol stand for.
_SORTS = {"?": "b", **dict.fromkeys("bhilq", "i"), **dict.fromkeys("BHILQ", "u"), **dict.fromkeys("efdg", "f"),
          "Zf": "c", "Zd": "c", "Zg": "c"}


def _block(value: Any) -> tuple[bytes, bytes] | None:
    """What the numbers in lent memory are and their bytes, or ``None`` for any other value, a single number of NumPy's among them."""
    if isinstance(value, (bytes, bytearray)) or not hasattr(value, "__len__"):
        return None
    try:
        if not hasattr(getattr(value, "dtype", None), "str") and hasattr(value, "__array__"):
            value = value.detach().cpu().__array__()  # a tensor, whose own type of numbers has another name
        memory = memoryview(value)
    except (TypeError, ValueError, RuntimeError, AttributeError):
        return _shown(value)
    if getattr(value, "dtype", None) is not None:
        return None if value.dtype.hasobject else (f"{value.dtype.str}{memory.shape}".encode(), memory.tobytes())
    letter = memory.format.lstrip("<=@")
    if letter not in _SORTS:
        return None
    order = "|" if memory.itemsize == 1 else "<"
    return f"{order}{_SORTS[letter]}{memory.itemsize}{memory.shape}".encode(), memory.tobytes()


def _shown(value: Any) -> tuple[bytes, bytes] | None:
    """The same of an array that has bytes and yet lends no memory, as one of dates."""
    kind = getattr(value, "dtype", None)
    if not hasattr(kind, "str") or not hasattr(value, "tobytes") or kind.hasobject:
        return None
    return f"{kind.str}{value.shape}".encode(), value.tobytes()


ResultKey = tuple[str, tuple[str, ...]]
"""An expert's identity and the digests of its inputs."""

# The kinds of values that the kernel tells apart, in its order.
_KINDS = (int, float, str, (tuple, list), Mapping, Choice, "index", "value", _block, "encode")


def value_digest(value: Any) -> str | None:
    """A content digest of ``value``, or ``None`` if its type has no canonical
    encoding. Equal digests mean equal values for the supported types: None,
    booleans, integers, floats (by their exact bits; NaN is unsupported),
    strings, sequences, string-keyed mappings, choices, and what lends its
    memory or shows itself as such an array, such as NumPy's arrays and the
    tensors of PyTorch (by the type of its numbers, its shape and its bytes;
    tuples and lists encode alike). Bytes themselves have no encoding."""
    digest = bytearray(32)
    return "sha256:" + digest.hex() if native.required("digests").digest(value, _KINDS, digest) else None


@dataclass(frozen=True)
class CacheStats:
    hits: int = 0
    misses: int = 0
    stored: int = 0


@dataclass(frozen=True)
class Checks:
    """Spot checks of one expert's cached outputs."""

    checked: int = 0
    mismatches: int = 0


class ResultCache(Held, settled=("check_rate", "limit")):
    """Outputs of pure experts by keys of the expert's identity and the
    digests of its inputs (``value_digest``), keeping at most
    ``limit`` entries, least recently used first out, and checking a
    ``check_rate`` fraction of hits. ``refuted`` names experts never to
    cache, such as those a purity attestation refutes.

    The kernel decides what is kept and by what number; this side has the
    outputs by those numbers."""

    def __init__(self, limit: int | None = None, check_rate: float = 0.0, seed: int = 0,
                 refuted: Collection[str] = ()) -> None:
        if not 0.0 <= check_rate <= 1.0:
            raise ValueError("check_rate must be in [0, 1]")
        self.limit, self.check_rate = limit, check_rate
        self._kernel = native.required("results")
        self._kept = self._kernel.open_results(-1 if limit is None else max(limit, 0), check_rate, seed % 2**64)
        self._outputs: dict[int, Any] = {}
        for identity in refuted:
            self._kernel.refute(self._kept, identity.encode())

    def __len__(self) -> int:
        return len(self._outputs)

    @property
    def stats(self) -> CacheStats:
        return CacheStats(**self._kernel.counts(self._kept))

    @property
    def checks(self) -> Mapping[str, Checks]:
        """The checks of every expert that was checked, by its identity."""
        known = self._kernel.checks(self._kept)
        return Reported({name.decode(): Checks(checked, mismatches) for name, checked, mismatches
                         in zip(known["names"], known["checked"], known["mismatches"]) if checked})

    @property
    def refuted(self) -> frozenset[str]:
        known = self._kernel.checks(self._kept)
        return frozenset(map(bytes.decode, compress(known["names"], known["refuted"])))

    def refutes(self, identity: str) -> bool:
        """Whether no output of this expert is to be used."""
        return self._kernel.is_refuted(self._kept, identity.encode())

    def lookup(self, key: ResultKey) -> tuple[bool, Any]:
        place = self._kernel.look_up(self._kept, key[0].encode(), "".join(key[1]).encode())
        return (True, self._outputs[place]) if place >= 0 else (False, None)

    def sample(self) -> bool:
        """Whether to check the current hit."""
        return self._kernel.sample(self._kept)

    def check(self, key: ResultKey, stored: Any, fresh: Any) -> bool:
        """Record a check of the entry ``key``; ``False`` if ``fresh``, the
        recomputed output, refutes the stored one. Outputs without a
        canonical encoding cannot be compared and are not counted."""
        stored_digest, fresh_digest = value_digest(stored), value_digest(fresh)
        if stored_digest is None or fresh_digest is None:
            return True
        self._kernel.check(self._kept, key[0].encode(), stored_digest == fresh_digest)
        self._let_go()
        return stored_digest == fresh_digest

    def store(self, key: ResultKey, value: Any) -> None:
        place = self._kernel.keep(self._kept, key[0].encode(), "".join(key[1]).encode())
        if place >= 0:
            self._outputs[place] = value
            self._let_go()

    def _let_go(self) -> None:
        for place in self._kernel.let_go(self._kept):
            del self._outputs[place]
