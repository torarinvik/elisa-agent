"""Running the Python reference of one kernel while every other kernel stays native."""

from collections.abc import Iterator
from contextlib import contextmanager
from types import ModuleType

import pytest

from nca import native


@contextmanager
def without_kernel(absent: str) -> Iterator[None]:
    """As if the kernel named ``absent`` were not compiled. The rest of the core still needs its own."""
    load = native.load

    def loaded(name: str, package: str = native.__name__) -> ModuleType | None:
        return None if (package, name) == (native.__name__, absent) else load(name, package)

    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(native, "load", loaded)
        yield
