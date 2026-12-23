"""Exact empirical category scoring, independent of category meanings (§36.68)."""

from collections.abc import Hashable, Sequence

from nca import native


def modal_score(keys: Sequence[Hashable], labels: Sequence[Hashable]) -> int:
    """Best observed constant-label accuracy within each key, as a count.

    Lawful stable hashing/equality and frozen observations are required.
    Numbering compares actual values even on hash collisions. This empirical
    score says nothing about unseen cases.
    """
    if len(keys) != len(labels):
        raise ValueError("category scoring needs aligned keys and labels")
    return int(native.required("decoders").modal_score(tuple(keys), tuple(labels), {}, {}))
