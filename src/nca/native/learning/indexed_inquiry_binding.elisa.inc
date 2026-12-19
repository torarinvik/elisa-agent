# The capsule owns one arena and the learner stored in it. Python never
# receives a borrowed address into the learner.
extern PyMem_Calloc(count: usize, bytes: usize) -> mutable void&?
extern PyMem_Free(pointer: mutable void&) -> void
extern PyList_Append(items: py::Object, item: py::Object) -> i32
extern PyCapsule_IsValid(capsule: py::Object, name: cstr) -> i32
extern PyCapsule_GetPointer(capsule: py::Object, name: cstr) -> mutable void&?
extern PyCapsule_New(pointer: mutable void&, name: cstr, release: fn(py::Object) -> void can[Memory.Release, Unsafe.PointerCast, Global{Read,Write}]) -> py::Object?

const InquiryCapsuleName: cstr = "nca.native.episodes.IndexedInquiry"

struct InquiryCapsule:
    arena: mutable Arena
    learner: mutable InquiryLoop::IndexedInquiry
    # Set when close releases the arena. The learner's storage is gone, and
    # the capsule's destructor frees only this record.
    closed: mutable bool

def release_inquiry_capsule(raw: mutable void&) -> void can[Memory.Release, Unsafe.PointerCast, Global{Read,Write}]:
    _ =
        owner: mutable InquiryCapsule& = raw.cast[mutable InquiryCapsule&]
        arena_free(&owner.arena) can Global{Read,Write}
    PyMem_Free(raw)

def drop_indexed_inquiry(capsule: py::Object) -> void can[Memory.Release, Unsafe.PointerCast, Global{Read,Write}]:
    raw: mutable void& = get PyCapsule_GetPointer(capsule, InquiryCapsuleName) else return
    release_inquiry_capsule(raw) can Global{Read,Write}

# Unwrap a capsule whose learner has not been closed.
def live_inquiry(capsule: py::Object) -> mutable InquiryCapsule&? can[Unsafe.PointerCast]:
    return null if PyCapsule_IsValid(capsule, InquiryCapsuleName) == 0
    owner: mutable InquiryCapsule& =
        raw: mutable void& = get PyCapsule_GetPointer(capsule, InquiryCapsuleName) else return null
        raw.cast[mutable InquiryCapsule&]
    null if owner.closed else owner

# Release the learner's arena now, so its cost is native work of a timed call
# rather than of a later garbage collection.
def close_indexed_inquiry(capsule: py::Object) -> void error[EpisodeError] can[Memory.Release, Unsafe.PointerCast, Global{Read,Write}]:
    owner: mutable InquiryCapsule& = get live_inquiry(capsule) else raise EpisodeError.InvalidContract
    owner.closed <- true
    arena_free(&owner.arena) can Global{Read,Write}

def open_indexed_inquiry(probes: i64, actions: i64, largest: i64, keep: f64, odds: bool, price: f64, limit: i64, result: py::Object) -> void error[EpisodeError] can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Global{Read,Write}]:
    raise EpisodeError.InvalidContract if probes < 0 or actions < 0 or largest < 0
    raw: mutable void& = get PyMem_Calloc(1, size_of(InquiryCapsule)) else raise EpisodeError.ResourceLimit
    published: mutable bool = false
    defer block:
        if not published:
            release_inquiry_capsule(raw) can Global{Read,Write}
    _ =
        owner: mutable InquiryCapsule& = raw.cast[mutable InquiryCapsule&]
        arena: mutable Arena& = &owner.arena
        settings: InquiryLoop::IndexedInquiryConfig = InquiryLoop::IndexedInquiryConfig{probes: probes.usize(), actions: actions.usize(), largest: largest.usize(), keep: keep, odds: odds, price: price, limit: limit}
        in arena:
            owner.learner <- try InquiryLoop::indexed_inquiry(settings)
    capsule: py::Object = get (PyCapsule_New(raw, InquiryCapsuleName, drop_indexed_inquiry) can Global{Read,Write}) else raise EpisodeError.ResourceLimit
    # From this point the capsule frees the arena, even if publication fails.
    published <- true
    defer block:
        Py_DecRef(capsule)
    raise EpisodeError.ResourceLimit if PyList_Append(result, capsule) != 0

def step_retained_inquiry(capsule: py::Object, rows: view[i64], actions: view[i64], good: view[u8], queries: view[i64], asked: view[i64], tallies: mutable view[f64], probes: mutable view[i64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
    if live_inquiry(capsule) is owner:
        arena: mutable Arena& = &owner.arena
        in arena:
            return (try InquiryLoop::step_indexed(&owner.learner, rows, actions, good, queries, asked, tallies, probes)).i64()
    raise EpisodeError.InvalidContract

def replay_retained_inquiry(capsule: py::Object, rows: view[i64], actions: view[i64], good: view[u8], ends: view[i64], queries: view[i64], asked: view[i64], query_ends: view[i64], probes: mutable view[i64], lengths: mutable view[i64], tallies: mutable view[f64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
    if live_inquiry(capsule) is owner:
        arena: mutable Arena& = &owner.arena
        in arena:
            batches: InquiryLoop::JudgedBatches = InquiryLoop::JudgedBatches{codes: rows, actions: actions, good: good, ends: ends, queries: queries, asked: asked, query_ends: query_ends, kinds: InquiryLoop::indexed_action_count(&owner.learner)}
            output: mutable InquiryLoop::BatchVotes = InquiryLoop::BatchVotes{probes: probes, lengths: lengths, tallies: tallies}
            return (try InquiryLoop::replay_retained_indexed(&owner.learner, batches, &output)).i64()
    for index in 0..<lengths.len |lengths|:
        lengths[index] <- -1
    raise EpisodeError.InvalidContract
