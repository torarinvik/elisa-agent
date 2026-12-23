"""Letting a test ask the reference for what it otherwise asks the package."""

from typing import Any

import pytest

from nca import decoding, priors
from reference import formats
from reference import priors as weighted


def use_reference(monkeypatch: pytest.MonkeyPatch, names: dict[str, Any]) -> None:
    """Put the reference in the place of the package's decoding and priors under the NAMES of a test module."""
    monkeypatch.setitem(names, "decoding", formats)
    monkeypatch.setitem(names, "priors", weighted)
    for name, value in list(names.items()):
        for package, reference in ((decoding, formats), (priors, weighted)):
            if value is getattr(package, name, None) is not None and hasattr(reference, name):
                monkeypatch.setitem(names, name, getattr(reference, name))
