"""Prefix parsing, counter decoding and certified incremental bands (§21–23).

Generic over ranked alphabets: a sequence of symbols, each read as its arity,
is decoded into exactly one tree written in prefix order, whatever the symbols
mean in a domain.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace
from typing import Any

from nca.buffers import doubles, flat, room, rows as rows_from, wholes
from nca.priors import (Decoded, Rows, _integer_symbols, _kernel, _native_format_symbols, _native_refusal,
                        sequence_log_weight as sequence_log_weight)


def _valid_arities(arities: Sequence[int]) -> bool:
    try:
        found = wholes(arities)
    except OverflowError:
        return _integer_symbols(arities) and all(a >= 0 for a in arities)
    except (TypeError, ValueError):
        return False
    return found.ndim == 1 and bool(_kernel().nonnegative_arities(found))


def _format_rows(log_probs: Rows, alphabet: Sequence[int]) -> memoryview:
    """The rows as numbers, of the shape their alphabet asks for."""
    if not len(alphabet) or not _valid_arities(alphabet) or len(set(alphabet)) != len(alphabet):
        raise ValueError("alphabet must contain distinct nonnegative arities")
    rows = doubles(log_probs)
    if rows.ndim != 2 or rows.shape[1] != len(alphabet):
        raise ValueError(_NOT_LOG_WEIGHTS)
    return rows


_NOT_LOG_WEIGHTS = "rows must contain log probabilities or finite log weights for each arity"


def parse(arities: Sequence[int]) -> list[list[int]] | None:
    """Children of each symbol of a prefix term, by position; ``None`` if the
    arities do not form exactly one term."""
    if not _valid_arities(arities):
        return None
    result, offset = _kernel().parse_tree_generic(_native_format_symbols(arities, len(arities))), len(arities) + 1
    return [result[offset + result[k]:offset + result[k + 1]] for k in range(len(arities))] if result else None


def decode(log_probs: Rows, alphabet: Sequence[int] = (0, 1, 2)) -> Decoded | None:
    """Decode an arity sequence from per-symbol arity log-probabilities
    (``log_probs[k, j]`` for arity ``alphabet[j]``) by the counter automaton:
    the state is the number of subterms still awaited, starting at 1; a
    symbol of arity ``a`` read while ``n ≥ 1`` are awaited leaves ``n − 1 + a``;
    the sequence is accepted when none remain at its end. ``None`` if no
    parseable sequence has positive weight. The alphabet must be nonempty and
    contain distinct nonnegative integer arities."""
    rows = _format_rows(log_probs, alphabet)
    arities, marginals = room("q", len(rows)), room("d", *rows.shape)
    try:
        log_z = _kernel().decode_terms(flat(rows), _native_format_symbols(alphabet, len(rows)),
                                       arities, flat(marginals))
    except _kernel().DecodingError as error:
        raise _native_refusal(error, "format decoding", Malformed=_NOT_LOG_WEIGHTS) from None
    return None if log_z is None else Decoded(tuple(arities.tolist()), log_z, marginals)


@dataclass(frozen=True, slots=True)
class DecodedBatch:
    """Many decoded sequences, packed: sequence ``i`` owns rows ``row_ends[i-1]:row_ends[i]``.

    ``found[i]`` is 0 when no parseable sequence of ``i`` has positive weight; its
    entries are then unspecified. Rows of ``arities`` and ``marginals`` follow the inputs.
    """

    row_ends: memoryview
    found: memoryview
    log_normalizers: memoryview
    arities: memoryview
    marginals: memoryview
    statuses: memoryview

    def decoded(self, index: int) -> Decoded | None:
        """Sequence ``index`` as ``decode`` returns it, for inspection."""
        if not self.found[index]:
            return None
        first, last = (int(self.row_ends[index - 1]) if index else 0), int(self.row_ends[index])
        return Decoded(tuple(int(a) for a in self.arities[first:last]), float(self.log_normalizers[index]),
                       rows_from(self.marginals, first, last))


def decode_many(log_probs: Rows, row_ends: Sequence[int],
                alphabet: Sequence[int] = (0, 1, 2), *, into: DecodedBatch | None = None) -> DecodedBatch:
    """Decode many sequences, packed end to end, as ``decode`` does each.

    ``log_probs`` holds every sequence's rows in turn and ``row_ends`` the cumulative row
    count after each. The first sequence refused raises what ``decode`` raises for it. A batch
    passed as ``into`` with the same shapes has its arrays reused, and is invalidated.
    """
    rows = doubles(log_probs)
    if not len(alphabet) or not _valid_arities(alphabet) or len(set(alphabet)) != len(alphabet):
        raise ValueError("alphabet must contain distinct nonnegative arities")
    if rows.ndim != 2 or rows.shape[1] != len(alphabet):
        raise ValueError("rows must hold one log weight for each arity")
    ends = wholes(row_ends)
    count, width = len(ends), len(alphabet)
    if (into is None or len(into.statuses) != count or len(into.arities) != len(rows)
            or into.marginals.shape != (len(rows), width)):
        into = DecodedBatch(ends, room("B", count), room("d", count), room("q", len(rows)), room("d", len(rows), width),
                            room("q", count))
    if _kernel().decode_many(flat(rows), ends, wholes(alphabet), into.statuses, into.log_normalizers, into.arities,
                             flat(into.marginals)) < 0:
        raise ValueError("row ends must rise to the number of rows")
    refused = _kernel().marked_batch(into.statuses, into.found)
    if refused >= 0:
        decode(rows_from(rows, int(ends[refused - 1]) if refused else 0, int(ends[refused])), alphabet)
    return replace(into, row_ends=ends)


@dataclass(frozen=True)
class Banded:
    """Decoding restricted to a band of counter values around a reference
    sequence (THEORY §23.2–23.3): the most probable parseable sequence in the
    band, the certified risk ``1 − x / (Z_band + U)``, and whether ``x ≥ U``
    certifies that the sequence is also the most probable overall."""

    arities: tuple[int, ...]
    risk: float
    exact: bool
    changes: int
    width: int


def band_changes(log_probs: Rows, reference: Sequence[int], slack: float) -> tuple[int, float]:
    """The least ``j`` with ``C * S^j / j! ≤ slack``, capped at one more
    than the row count, and a bound on mass with at least ``j`` changes.
    ``S`` is summed off-reference mass and ``C`` is the product of
    ``max(1, row mass)``. Beyond the row count the tail is exactly zero.
    A positive tail below the floating-point range is returned as the smallest
    positive float; this calculation is not an outward-rounding guarantee."""
    rows = doubles(log_probs)
    try:
        selected = wholes(reference)
    except (TypeError, ValueError, OverflowError) as error:
        raise ValueError(_NO_REFERENCE) from error
    if rows.ndim != 2 or selected.shape != rows.shape[:1] or rows.shape[1] == 0:
        raise ValueError(_NO_REFERENCE)
    if not 0 < slack < 1:
        raise ValueError(_SLACK)
    try:
        found = _kernel().excluded_changes(flat(rows), wholes(range(rows.shape[1])), selected, slack)
    except _kernel().DecodingError as error:
        raise _native_refusal(error, "band tail", Shape=_NO_REFERENCE, Malformed=_NO_REFERENCE) from None
    return found["changes"], found["weight"]


_SLACK = "slack must be strictly between zero and one"
_NO_REFERENCE = "reference must index each valid log-probability row"


def decode_banded(log_probs: Rows, alphabet: Sequence[int] = (0, 1, 2),
                  slack: float = 1e-4) -> Banded | None:
    """``decode`` with the dynamic programs restricted to counter values within
    ``max(alphabet) * (j − 1)`` of each symbol's most
    probable arity sequence. ``j`` starts at
    ``band_changes`` and widens until the tail bound is at most ``slack``
    times the band's weight, so the risk is within ``slack`` of the exact one
    (THEORY §23.3). ``None`` if no parseable sequence has positive weight.
    Arities beyond any length are cut to the largest that the band counts."""
    rows = _format_rows(log_probs, alphabet)
    if not 0 < slack < 1:
        raise ValueError(_SLACK)
    try:
        found = _kernel().decode_terms_banded(flat(rows), _native_format_symbols(alphabet, _LARGEST_NATIVE_ARITY), slack)
    except _kernel().DecodingError as error:
        raise _native_refusal(error, "format decoding",
                              Malformed="rows must contain log probabilities with mass at most one") from None
    return None if found is None else _banded(found)


def _within_native_arities(alphabet: Sequence[int]) -> bool:
    """Whether the kernel can count a band of these arities' multiples."""
    return all(a <= _LARGEST_NATIVE_ARITY for a in alphabet)


_LARGEST_NATIVE_ARITY = 2 ** 31 - 1


def _banded(found: Mapping[str, Any]) -> Banded:
    return Banded(tuple(found["arities"]), found["risk"], found["exact"], found["changes"], 2 * found["half"] + 1)


from nca.decoding.cursors import (
    Split as Split,
    CertifiedSplit as CertifiedSplit,
)
