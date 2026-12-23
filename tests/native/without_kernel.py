"""Doing without one kernel, or with a Python reference in its place, while every other kernel stays native."""

from collections.abc import Iterator
from contextlib import contextmanager
from types import ModuleType

import pytest

from nca import native


@contextmanager
def without_kernel(absent: str, instead: ModuleType | None = None) -> Iterator[None]:
    """As if the kernel named ``absent`` were not compiled, or as if ``instead`` were that kernel."""
    load = native.load

    def loaded(name: str, package: str = native.__name__) -> ModuleType | None:
        return instead if (package, name) == (native.__name__, absent) else load(name, package)

    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(native, "load", loaded)
        yield
