"""Reading a folder of objects as it was in Python, to compare the native reader with."""

import hashlib
from pathlib import Path

from nca.objects import Object, Ref, Store
from nca.objects.store import _decode, _ready


def opened(directory: Path) -> Store:
    """``Store.open`` in Python."""
    store = Store()
    pending: dict[Ref, Object] = {}
    for path in sorted(directory.glob("*.json")):
        encoded = path.read_bytes()
        if hashlib.sha256(encoded).hexdigest() != path.stem:
            raise ValueError(f"{path.name} does not match its digest")
        pending[f"sha256:{path.stem}"] = _decode(f"sha256:{path.stem}", encoded)
    while pending:
        ready = [ref for ref, obj in pending.items() if _ready(store, obj)]
        if not ready:
            raise ValueError("objects refer to references missing from the store")
        for ref in ready:
            store.put(pending.pop(ref))
    return store
