"""One memory: working memory whose channels page to a durable store (§64), and typed records in it (§43).

Payload codecs and retrieval strategies belong to external experts. Capacity
counts logical encoded bytes, not database pages/indexes or resident memory.
The host provisions/closes the store; this is not an OS isolation boundary.
The older SQLite backend is loaded when one of its names is first asked for.
"""
from importlib import import_module
from typing import TYPE_CHECKING

from nca.memory.backend import MemoryBackend as MemoryBackend
from nca.memory.indexed_records import MemoryStore as MemoryStore
from nca.memory.records import (
    MemoryFull as MemoryFull,
    MemoryRecord as MemoryRecord,
    _decode as _decode,
)
from nca.memory.channels import Store as Store
from nca.memory.indexed_records import record_store as record_store
from nca.memory.keeping import Access as Access
from nca.memory.keeping import Groups as Groups
from nca.memory.keeping import Guarded as Guarded
from nca.memory.keeping import Keeping as Keeping
from nca.memory.keeping import ReadTogether as ReadTogether
from nca.memory.keeping import Recent as Recent
from nca.memory.keeping import Use as Use
from nca.memory.keeping import hindsight as hindsight
from nca.memory.replay import replay_reads as replay_reads
from nca.memory.replay import replay_points as replay_points
from nca.memory.replay import hindsight_into as hindsight_into
from nca.memory.replay import ResidencyReplay as ResidencyReplay
from nca.memory.replay import ResidencyReport as ResidencyReport
from nca.memory.replay import ResidencyTrace as ResidencyTrace
from nca.memory.working import Codec as Codec
from nca.memory.working import Entry as Entry
from nca.memory.working import Scratchpad as Scratchpad
from nca.memory.working import WorkingMemory as WorkingMemory
from nca.memory.indexed_records import IndexedRecords as IndexedRecords
from nca.memory.indexed import (
    CachedPageReadResult as CachedPageReadResult,
    ChannelStep as ChannelStep,
    ChannelState as ChannelState,
    ChannelBatch as ChannelBatch,
    ChannelWrite as ChannelWrite,
    ChannelRead as ChannelRead,
    ChannelRow as ChannelRow,
    IndexedStore as IndexedStore,
    PageChange as PageChange,
    PageLookup as PageLookup,
    PageReadResult as PageReadResult,
    PageReceipt as PageReceipt,
    StoreConflict as StoreConflict,
    UncertainCommit as UncertainCommit,
)

if TYPE_CHECKING:
    from nca.memory.journal import PageFrame as PageFrame
    from nca.memory.journal import PageJournal as PageJournal
    from nca.memory.store import Records as Records

_SQLITE = {"PageFrame": "nca.memory.journal", "PageJournal": "nca.memory.journal", "Records": "nca.memory.store"}


def __getattr__(name: str) -> object:
    if name not in _SQLITE:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    return getattr(import_module(_SQLITE[name]), name)
