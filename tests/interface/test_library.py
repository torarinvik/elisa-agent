"""Read the store that the C caller of the core's library wrote."""

from pathlib import Path

from nca.memory.indexed import IndexedStore


def test_c_caller_and_python_share_a_store(agent_library: Path) -> None:
    store = IndexedStore(agent_library / "store")
    receipt = store.inspect()
    assert (receipt["store"], receipt["clock"]) == (7, 40)
    rows = store.read_channel("seen")["rows"]
    assert [(row["address"], row["bytes"]) for row in rows] == [
        (step, f"entry {step}".encode()) for step in range(25, 41)]
