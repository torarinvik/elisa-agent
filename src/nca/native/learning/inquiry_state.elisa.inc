"""
What an inquiring learner keeps (THEORY §54): its judgements whole, the probes it looks at, how
its actions are joined, and what its judgements say over the probes it looks at.

Actions are numbered in the order they were first judged, whatever the caller names them. An
action that joined another is read through a turn of the probes and counted under the other's
number. Without turns the judgements are counted as they were given.
"""
include "./relevance/store.elisa.inc"
include "./probe_costs.elisa.inc"
include "./turn_alignment.elisa.inc"
include "./view_growth.elisa.inc"
include "../planner/rows.elisa.inc"

struct InquiryWays:
    # Weigh the sets of probes by their odds (§53.9).
    odds: bool
    # Take two probes up together where none helps alone (§54.13), and among equals the one that
    # reads the fewest values (§54.15).
    pairs: bool
    coarsest: bool
    # Keep only each action's cheapest set of probes whenever the actions are joined anew (§54.9).
    sheds: bool
    # Take turns for likenesses (§54.10), and hold joins until they are refuted beyond chance (§54.8).
    alike: bool
    steady: bool

struct InquirySettings:
    probes: usize
    # The most probes a set reads.
    largest: usize
    # What a contradicted set keeps of its weight, and the price of a class.
    keep: f64
    price: f64
    # The most probes to look at, and how many others are counted in full, or -1 for all.
    limit: i64
    shortlist: i64
    # How many actions there are, numbered from 0, or -1 where the caller names them freely.
    actions: i64
    ways: InquiryWays

struct InquiryRows:
    # `probes` codes a judgement, the action's number and 1 where it was good.
    codes: mutable darray[i64]
    actions: mutable darray[i64]
    good: mutable darray[u8]
    highest: mutable i64

struct InquiryActions:
    # The number of a caller's action, and the caller's name of a number.
    numbers: mutable NumberMap
    names: mutable darray[i64]
    # For each action the one it is counted under, itself or an earlier one, and its turn.
    frames: mutable darray[i64]
    # For each action a row of turns, 1 for those that leave its judgements as they are, and the
    # probe that tells such images apart, or -1. Joined actions have none of their own.
    same: mutable darray[u8]
    pivots: mutable darray[i64]
    # Whether the pivots were chosen for another view or other joins.
    stale: mutable bool

# With turns, the judgements as they are counted: each through its action's turn and in the image
# that reads first, and under the number its action is counted under.
struct InquirySight:
    codes: mutable darray[i64]
    kinds: mutable darray[i64]

# When a further probe could next explain an action more cheaply. Costs never fall as judgements
# are added, so until the set that explained an action best costs more than any set with a
# further probe did, the judgements need not be counted again.
struct InquiryGate:
    holds: mutable bool
    # For each action the least cost of a set with a further probe when last counted.
    bounds: mutable darray[f64]
    # For each action the probes of its cheapest set, each -1 past the last, the judgements outside
    # their class's majority, the classes, and the bad and good judgements.
    witnesses: mutable darray[i64]
    misses: mutable darray[i64]
    classes: mutable darray[i64]
    verdicts: mutable darray[i64]
    counted: mutable RelevanceCounts

# What each action read where it was judged good, for sets of at most `together` probes (`unmet`).
struct InquiryMeetings:
    together: mutable usize
    judged: mutable usize
    counted: mutable RelevanceCounts

struct InquiryState:
    settings: InquirySettings
    # `probes` places a turn, the first the identity.
    turns: darray[i64]
    rows: mutable InquiryRows
    actions: mutable InquiryActions
    sight: mutable InquirySight
    view: mutable darray[i64]
    counted: mutable RelevanceCounts
    gate: mutable InquiryGate
    meetings: mutable InquiryMeetings
    random: mutable u64

struct InquiryLearner:
    memory: owned region
    state: mutable InquiryState @memory

# Judgements to count, their codes no larger than there are any.
struct InquiryTable:
    codes: darray[i64]
    kinds: darray[i64]
    good: darray[u8]
    values: usize
    probes: usize
    count: usize

module InquiryParts:
    public:
        def rules(settings: InquirySettings&, width: usize) -> RelevanceState::Settings:
            # A set cannot read more members than this view exposes.
            RelevanceState::Settings{width: width, largest: min(width, settings.largest), keep: settings.keep, negligible: 1e-9, odds: settings.ways.odds}

        # The rules of a table that only counts classes.
        def counting(settings: InquirySettings&, largest: usize) -> RelevanceState::Settings:
            RelevanceState::Settings{width: settings.probes, largest: min(settings.probes, largest), keep: 0.0, negligible: 0.5, odds: true}

        def turned(state: InquiryState&) -> bool:
            state.turns.count > state.settings.probes

        def turn_count(state: InquiryState&) -> usize:
            state.turns.count / state.settings.probes if state.settings.probes > 0 else 1

        def judgements(state: InquiryState&) -> usize:
            state.rows.good.count

        # The number of the action under which action `number`'s judgements are counted.
        def kind_of(state: InquiryState&, number: i64) -> i64 can[Abort.Panic]:
            state.actions.frames[2 * number.usize()] if number >= 0 else -1

        # The number of a caller's action, or -1 where it was never judged.
        def number_of(state: InquiryState&, action: i64) -> i64 can[Abort.Panic]:
            NumberMaps::found(&state.actions.numbers, action, -1) if action >= 0 else -1

        def codes[@owner](state: InquiryState& @owner) -> view[i64] @owner:
            state.sight.codes[:] if turned(state) else state.rows.codes[:]

        def kinds[@owner](state: InquiryState& @owner) -> view[i64] @owner:
            state.sight.kinds[:] if turned(state) else state.rows.actions[:]

        def refill[T](column: mutable darray[T]&, values: view[T]) -> void can[Memory.Allocate, Abort.Panic]:
            column.resize(0)
            column.extend(values)

        def cleared(column: mutable darray[i64]&, count: usize) -> void can[Memory.Allocate, Abort.Panic]:
            column.resize(count)
            for place in 0..<count |column|:
                column[place] <- 0

        # A copy of the judgements to count while the learner changes.
        def table(state: InquiryState&, codes: view[i64], kinds: view[i64]) -> InquiryTable can[Memory.Allocate, Abort.Panic]:
            ranks, values = ranked(codes, state.rows.highest)
            InquiryTable{codes: ranks, kinds: kinds.clone(), good: state.rows.good.clone(), values: values, probes: state.settings.probes, count: state.actions.names.count}

        def judged(table: InquiryTable&) -> ProbeCosts::Judgements:
            ProbeCosts::Judgements{codes: table.codes[:], actions: table.kinds[:], good: table.good[:], probes: table.probes, values: table.values, kinds: table.count}

        def aligned(table: InquiryTable&, turns: view[i64]) -> TurnAlignment::AlignedJudgements:
            TurnAlignment::AlignedJudgements{raw: table.codes[:], probes: table.probes, actions: table.kinds[:], good: table.good[:], turns: turns, values: table.values}

    private:
        const Dense: i64 = 256

        # The codes themselves, unless they are few for how high they are: then their ranks, which
        # keep their order and equality, so that tables by code stay as small as the judgements.
        def ranked(codes: view[i64], highest: i64) -> (codes: darray[i64], values: usize) can[Memory.Allocate, Abort.Panic]:
            return (codes.clone(), (highest + 1).usize()) if highest < Dense or highest.usize() / 4 < codes.len
            distinct: darray[i64] =
                sorted: darray[i64] = in_order(codes.clone())
                [code for place, code in sorted.enumerate() if place == 0 or sorted[place - 1] != code]
            ([place_in(distinct[:], code) for code in codes], distinct.count)

        def in_order(codes: mutable darray[i64]) -> darray[i64] can[Abort.Panic, Unsafe.UncheckedIndex]:
            _ = |codes|
                sort(&codes, lower)
            codes

        def lower(left: i64, right: i64) -> bool:
            left < right

        def place_in(ascending: view[i64], code: i64) -> i64 can[Abort.Panic]:
            while low < high |low: usize = 0, high: usize = ascending.len| -> low.i64():
                middle: usize = (low + high) / 2
                low, high <- (middle + 1, high) if ascending[middle] < code else (low, middle)
