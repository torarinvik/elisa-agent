"""Entry points shared by native discovery and composite installation."""

from importlib import metadata


GROUP = "nca.packages"


def contributions(group: str = GROUP) -> list[metadata.EntryPoint]:
    """Enumerate package providers deterministically before importing any of them."""
    found = sorted(metadata.entry_points(group=group), key=lambda entry: entry.name)
    for previous, entry in zip(found, found[1:]):
        if previous.name == entry.name:
            raise ValueError(f"package {entry.name} is contributed twice: "
                             f"{previous.value} and {entry.value}")
    return found
