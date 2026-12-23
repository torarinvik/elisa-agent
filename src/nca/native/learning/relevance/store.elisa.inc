"""
The counts of RelevanceState (§53) in memory that grows with them. A store is made for a family
of sets, whose members may name columns of rows wider than an observation. It is counted afresh
in blocks, so that its table is only as large as the classes met.
"""
include "./state.elisa.inc"

struct RelevanceCounts:
    # Fixed for this view, shared by every vote and judgement.
    members: mutable darray[i64]
    ends: mutable darray[i64]
    alive: mutable darray[u8]
    predicted: mutable darray[u8]
    contradicted: mutable darray[i64]
    right: mutable darray[i64]
    weight: mutable darray[f64]
    keys: mutable darray[i64]
    counts: mutable darray[i64]
    used: mutable darray[i64]

# Judgements in rows of `width` codes. `kinds` is above every row's action, and `contexts` names
# each action's context, or is empty where each action is one of its own.
struct RelevanceRows:
    codes: view[i64]
    actions: view[i64]
    good: view[u8]
    kinds: usize
    width: usize
    contexts: view[i64]

module RelevanceStore:
    private:
        const FirstSlots: usize = 64
        # How many judgements the table makes room for at a time when all are counted afresh.
        const Block: usize = 64

        def records_of(counted: mutable RelevanceCounts&, contexts: view[i64]) -> RelevanceState::Records:
            RelevanceState::Records{alive: counted.alive[:], predicted: counted.predicted[:], contradicted: counted.contradicted[:], right: counted.right[:], weight: counted.weight[:], contexts: contexts}

        def classes_of(counted: mutable RelevanceCounts&) -> RelevanceState::Classes:
            RelevanceState::Classes{keys: counted.keys[:], counts: counted.counts[:], used: counted.used[:]}

        def judged(rules: RelevanceState::Settings&, counted: mutable RelevanceCounts&, rows: RelevanceRows&) -> i64 can[Memory.Allocate, Abort.Panic]:
            RelevanceState::judge_family(rules, records_of(counted, rows.contexts), classes_of(counted), counted.members[:], counted.ends[:], rows.codes, rows.actions, rows.good, rows.width)

        def widened(rules: RelevanceState::Settings&, counted: mutable RelevanceCounts&, slots: usize) -> void can[Memory.Allocate, Abort.Panic]:
            return if slots <= counted.counts.count / 2
            keys: mutable darray[i64] = counted.keys.clone()
            counts: mutable darray[i64] = counted.counts.clone()
            used: mutable darray[i64] = counted.used.clone()
            emptied(rules, counted, slots)
            RelevanceState::regrow(rules, RelevanceState::Classes{keys: keys[:], counts: counts[:], used: used[:]}, classes_of(counted))

        def emptied(rules: RelevanceState::Settings&, counted: mutable RelevanceCounts&, slots: usize) -> void can[Memory.Allocate, Abort.Panic]:
            counted.keys.resize(slots * (2 + rules.largest))
            counted.counts.resize(2 * slots)
            RelevanceState::clear_classes(classes_of(counted))

        def lengthened(rules: RelevanceState::Settings&, counted: mutable RelevanceCounts&, size: usize) -> void can[Memory.Allocate, Abort.Panic]:
            held: usize = counted.alive.count
            return if size <= held
            counted.alive.resize(size)
            counted.predicted.resize(size)
            counted.contradicted.resize(size)
            counted.right.resize(size)
            counted.weight.resize(size)
            RelevanceState::initialize_records(records_of(counted, counted.ends[:0]), held, rules.odds)

    public:
        # Nothing counted, over the sets of at most `rules.largest` of `selected`'s columns.
        def empty(rules: RelevanceState::Settings&, selected: view[i64]) -> RelevanceCounts can[Memory.Allocate, Abort.Panic]:
            requires selected.len == rules.width
            members, ends = RelevanceState::family(rules.width, rules.largest)
            RelevanceCounts{members: [selected[member.usize()] for member in members], ends: ends, alive: [], predicted: [], contradicted: [], right: [], weight: [], keys: [-1 for _ in 0..<FirstSlots * (2 + rules.largest)], counts: [0 for _ in 0..<2 * FirstSlots], used: [0]}

        # Count judgements in order. An error leaves the counts as they were.
        def add(rules: RelevanceState::Settings&, counted: mutable RelevanceCounts&, rows: RelevanceRows&) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            return if judged(rules, counted, rows) == RelevanceState::Judged
            _ = |counted|
                sets: usize = counted.ends.count - 1
                raise EpisodeError.ResourceLimit if rows.kinds > (0x7FFFFFFFFFFFFFFF.usize() / 8) / sets
                widened(rules, counted, try RelevanceState::table_slots(counted.counts.count / 2, counted.used[0].usize(), sets, rows.actions.len, rules.largest))
                lengthened(rules, counted, rows.kinds * sets)
            applied: i64 = judged(rules, counted, rows)
            assert applied == RelevanceState::Judged

        # Forget all and count these judgements over the sets of `selected`'s columns.
        def afresh(rules: RelevanceState::Settings&, counted: mutable RelevanceCounts&, selected: view[i64], rows: RelevanceRows&) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            requires selected.len == rules.width
            _ = |counted|
                members, ends = RelevanceState::family(rules.width, rules.largest)
                counted.members.resize(0)
                counted.members.extend([selected[member.usize()] for member in members])
                counted.ends.resize(0)
                counted.ends.extend(ends[:])
            cleared(rules, counted)
            for first in 0..<(rows.actions.len + Block - 1) / Block |counted|:
                start: usize = first * Block
                stop: usize = min(start + Block, rows.actions.len)
                try add(rules, counted, RelevanceRows{codes: rows.codes[start * rows.width:stop * rows.width], actions: rows.actions[start:stop], good: rows.good[start:stop], kinds: rows.kinds, width: rows.width, contexts: rows.contexts})

        # The weight that judges each query good and the weight that judges it bad, two to a query. Rows are
        # `width` codes, and a single row serves all queries.
        def votes(rules: RelevanceState::Settings&, counted: mutable RelevanceCounts&, contexts: view[i64], width: usize, queries: view[i64], asked: view[i64], tallies: mutable view[f64]) -> void can[Memory.Allocate, Abort.Panic]:
            RelevanceState::votes_family(rules, records_of(counted, contexts), classes_of(counted), counted.members[:], counted.ends[:], queries, asked, tallies, width)

        # Forget all judgements.
        def cleared(rules: RelevanceState::Settings&, counted: mutable RelevanceCounts&) -> void can[Memory.Allocate, Abort.Panic]:
            emptied(rules, counted, FirstSlots)
            counted.alive.resize(0)

        # Forget all judgements and make room for as many new ones, in the memory already held where it suffices.
        def restarted(rules: RelevanceState::Settings&, counted: mutable RelevanceCounts&, rows: usize) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            emptied(rules, counted, try RelevanceState::table_slots(FirstSlots, 0, counted.ends.count - 1, rows, rules.largest))
            counted.alive.resize(0)

        # Count one judgement of an action in the class of what `members` read in `row`, apart from the sets of
        # the store: what the class held before.
        def tallied(rules: RelevanceState::Settings&, counted: mutable RelevanceCounts&, members: view[i64], row: view[i64], action: i64, good: bool) -> RelevanceState::Tally can[Memory.Allocate, Abort.Panic]:
            requires members.len <= rules.largest
            if 2 * (counted.used[0].usize() + 1) > counted.counts.count / 2:
                widened(rules, counted, counted.counts.count)
            RelevanceState::tallied(rules, classes_of(counted), members, row, action, good)

        # How many sets past the empty one read in `row` what they read in no judgement of the action.
        def unmet(rules: RelevanceState::Settings&, counted: mutable RelevanceCounts&, row: view[i64], action: i64) -> usize can[Abort.Panic]:
            RelevanceState::unmet(rules, classes_of(counted), counted.members[:], counted.ends[:], row, action)

        # How many sets of a context are not dropped.
        def surviving(counted: RelevanceCounts&, context: usize) -> usize can[Abort.Panic]:
            sets: usize = counted.ends.count - 1
            return sets if (context + 1) * sets > counted.alive.count
            (kept + (1 if held == 1 else 0) for held in counted.alive[context * sets:(context + 1) * sets] with kept: usize = 0)
