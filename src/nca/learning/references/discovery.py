"""The Python reference of the native fitting of decoders (``nca.learning.discovery.fit_decoder``)."""

from collections import Counter
from collections.abc import Hashable, Sequence


def fitted_labels(keys: Sequence[Hashable], labels: Sequence[Hashable]) -> tuple[dict[Hashable, Hashable], Hashable]:
    """The label that each key had most often, and the one seen most often at all; of several the first."""
    counts: dict[Hashable, Counter[Hashable]] = {}
    for key, label in zip(keys, labels, strict=True):
        counts.setdefault(key, Counter())[label] += 1
    return {key: count.most_common(1)[0][0] for key, count in counts.items()}, Counter(labels).most_common(1)[0][0]
