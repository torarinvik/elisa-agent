# Python holds a retained learner as a `RetainedInquiry` object that owns one
# region and the learner that lives in it. Python never receives an address
# into the learner, and collecting the object frees the region.

# The first block of a learner's region; the region grows as the learner does.
const InquiryRegionBytes: usize = 65536

struct RetainedInquiry:
    memory: owned region
    learner: mutable InquiryLoop::IndexedInquiry @memory

def open_indexed_inquiry(probes: i64, actions: i64, largest: i64, keep: f64, odds: bool, price: f64, limit: i64) -> RetainedInquiry error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    raise EpisodeError.InvalidContract if probes < 0 or actions < 0 or largest < 0
    settings: InquiryLoop::IndexedInquiryConfig = InquiryLoop::IndexedInquiryConfig{probes: probes.usize(), actions: actions.usize(), largest: largest.usize(), keep: keep, odds: odds, price: price, limit: limit}
    region memory(InquiryRegionBytes)
    RetainedInquiry{memory: move memory, learner: try InquiryLoop::indexed_inquiry(settings)}

# Release the learner's region now, so its cost is native work of a timed call
# rather than of a later garbage collection. The Python object is left empty.
def close_indexed_inquiry(inquiry: RetainedInquiry) -> void can[Memory.Release]:
    destroy inquiry

def step_retained_inquiry(inquiry: mutable RetainedInquiry&, rows: view[i64], actions: view[i64], good: view[u8], queries: view[i64], asked: view[i64], tallies: mutable view[f64], probes: mutable view[i64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    (try InquiryLoop::step_indexed(&inquiry.learner, rows, actions, good, queries, asked, tallies, probes)).i64()

def replay_retained_inquiry(inquiry: mutable RetainedInquiry&, rows: view[i64], actions: view[i64], good: view[u8], ends: view[i64], queries: view[i64], asked: view[i64], query_ends: view[i64], probes: mutable view[i64], lengths: mutable view[i64], tallies: mutable view[f64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    batches: InquiryLoop::JudgedBatches = InquiryLoop::JudgedBatches{codes: rows, actions: actions, good: good, ends: ends, queries: queries, asked: asked, query_ends: query_ends, kinds: InquiryLoop::indexed_action_count(&inquiry.learner)}
    output: mutable InquiryLoop::BatchVotes = InquiryLoop::BatchVotes{probes: probes, lengths: lengths, tallies: tallies}
    (try InquiryLoop::replay_retained_indexed(&inquiry.learner, batches, &output)).i64()
